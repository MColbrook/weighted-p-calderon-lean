module
public import AnnularGreenHarmonic
public import Proof.CalderonN.GreenDilation

/-! Actual spatial dilation of annular Green data, retaining dimension two.
Adapted from pinned BSD-3-Clause OpenAICalderon GreenDilation with the SAME
power/Jacobian cancellation. The old column-L1 transport is replaced by a
proved compact-Laplacian support pullback. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set MeasureTheory Filter
open scoped ContDiff ENNReal Pointwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ}

private theorem scale_inverse_smul (lam : ℝ) (hlam : lam ≠ 0) (x : X n) :
    lam⁻¹ • (lam • x) = x := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]

theorem AnnularGreenGerm.dilated (hn : 2 ≤ n) {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : MetricField n}
    (hg : SmoothMetric Ω g) {G : X n × X n → ℝ} (hG : AnnularGreenGerm Ω g G) {lam : ℝ} (hlam : 0 < lam) :
    AnnularGreenGerm {x | lam • x ∈ Ω} (dilatedMetric g lam) (dilatedGreen G lam) := by
  let T : Set (X n) := {x | lam • x ∈ Ω}
  let L : X n →L[ℝ] X n := lam • ContinuousLinearMap.id ℝ (X n)
  let E := Homeomorph.smulOfNeZero lam⁻¹ (inv_ne_zero hlam.ne') (α := X n)
  have hT : IsOpen T := hΩ.preimage L.continuous
  have hSmul (x x' : X n) (hx : x ≠ x') : lam • x ≠ lam • x' := fun h =>
    hx (by simpa only [scale_inverse_smul lam hlam.ne'] using congrArg (fun z : X n => lam⁻¹ • z) h)
  have hmap : MapsTo (fun p : X n × X n => (lam • p.1, lam • p.2)) (OffDiagonal T) (OffDiagonal Ω) :=
    fun p hp => ⟨hp.1, hp.2.1, hSmul p.1 p.2 hp.2.2⟩
  have hsm : ContDiff ℝ ∞ (fun p : X n × X n => (lam • p.1, lam • p.2)) :=
    (L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
  refine ⟨contDiffOn_const.mul (hG.1.comp hsm.contDiffOn hmap), ?_, ?_⟩
  · intro q hq
    exact congrArg (fun v : ℝ => lam ^ (n - 2) * v) (hG.2.1 _ (hmap hq))
  · intro y hy
    intro φ hφ hφc hφT hSep
    let Φ : X n → ℝ := φ ∘ E
    have hΦ : ContDiff ℝ ∞ Φ :=
      hφ.comp (lam⁻¹ • ContinuousLinearMap.id ℝ (X n)).contDiff
    have hΦc : HasCompactSupport Φ := hφc.comp_homeomorph E
    have hΦΩ : tsupport Φ ⊆ Ω := by
      rw [tsupport_comp_eq_preimage φ E]
      intro z hz
      have hz' : lam • (lam⁻¹ • z) ∈ Ω := hφT hz
      simpa only [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] using hz'
    have hback : dilatedMetric (dilatedMetric g lam) lam⁻¹ = g := by
      funext z
      simp only [dilatedMetric, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    have hLap (x : X n) :
        laplace g Φ (lam • x) =
          lam⁻¹ ^ 2 * laplace (dilatedMetric g lam) φ x := by
      by_cases hx : x ∈ T
      · have hmem : lam⁻¹ • (lam • x) ∈ T := by
          simpa only [scale_inverse_smul lam hlam.ne'] using hx
        have hh := laplace_dilated hT (smoothMetric_dilated hg lam) hφ.contDiffOn hmem
        change laplace g (fun z => φ (lam⁻¹ • z)) (lam • x) = _
        simpa only [hback,scale_inverse_smul lam hlam.ne'] using hh
      · have hz1 : laplace (dilatedMetric g lam) φ x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hφT (tsupport_laplace_subset _ _ h)))
        have hz2 : laplace g Φ (lam • x) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hΦΩ (tsupport_laplace_subset _ _ h)))
        rw [hz1,hz2,mul_zero]
    let M := Homeomorph.smulOfNeZero lam hlam.ne' (α := X n)
    have hTS : tsupport ((laplace g Φ) ∘ M) =
        tsupport (laplace (dilatedMetric g lam) φ) := by
      apply congrArg closure
      ext x
      change laplace g Φ (lam • x) ≠ 0 ↔
        laplace (dilatedMetric g lam) φ x ≠ 0
      rw [hLap]
      have hC : lam⁻¹ ^ 2 ≠ (0 : ℝ) := pow_ne_zero 2 (inv_ne_zero hlam.ne')
      constructor
      · intro hh hz
        exact hh (by rw [hz,mul_zero])
      · intro hh hz
        exact hh ((mul_eq_zero.mp hz).resolve_left hC)
    have hSepOriginal : lam • y ∉ tsupport (laplace g Φ) := by
      intro hyS
      apply hSep
      rw [← hTS,tsupport_comp_eq_preimage]
      exact hyS
    let H (z : X n) := G (z, lam • y) * (-laplace g Φ z) * Real.sqrt (g z).det
    have hH : (∫ z in Ω, H z) = Φ (lam • y) :=
      hG.2.2 (lam • y) hy Φ hΦ hΦc hΦΩ hSepOriginal
    have hEqT : lam • T = Ω := by
      ext z
      rw [mem_smul_set_iff_inv_smul_mem₀ hlam.ne']
      change lam • (lam⁻¹ • z) ∈ Ω ↔ z ∈ Ω
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    have hdim : Module.finrank ℝ (X n) = n := finrank_euclideanSpace_fin
    have hscale : lam ^ n = lam ^ (n - 2) * lam ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    calc
      _ = ∫ x in T, lam^n * H (lam • x) := by
        apply setIntegral_congr_fun hT.measurableSet
        intro x hx
        have hΦlap : laplace g Φ (lam • x) = lam⁻¹ ^ 2 * laplace (dilatedMetric g lam) φ x := by
          have hmem : lam⁻¹ • (lam • x) ∈ T := by simpa only [scale_inverse_smul lam hlam.ne'] using hx
          have h := laplace_dilated hT (smoothMetric_dilated hg lam) hφ.contDiffOn hmem
          change laplace g (fun z => φ (lam⁻¹ • z)) (lam • x) = _
          simpa only [hback, scale_inverse_smul lam hlam.ne'] using h
        simp only [dilatedGreen, chartVolume, dilatedMetric, H, hΦlap, hscale]
        field_simp [hlam.ne']
      _ = lam^n * ((lam^n)⁻¹ * ∫ z in Ω, H z) := by
        rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume H T hlam, hdim, hEqT, smul_eq_mul]
      _ = Φ (lam • y) := by rw [hH, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hlam.ne'), one_mul]
      _ = φ y := congrArg φ (scale_inverse_smul lam hlam.ne' y)


end WeightedCalderon.GreenSource
end
