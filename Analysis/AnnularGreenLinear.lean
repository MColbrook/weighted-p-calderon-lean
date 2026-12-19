module
public import AnnularGreenHarmonic
public import Proof.CalderonN.LinearGreen
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual linear-chart transport of annular Green data. Adapted from pinned
BSD-3-Clause OpenAICalderon LinearGreen: SAME true determinant/Jacobian
cancellation; discarded column-L1 transport is replaced by a PROVED compact
Laplacian support pullback. AI adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set MeasureTheory
open scoped ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ} [NeZero n]

private theorem map_volume_linearChart (A : (X n) ≃L[ℝ] (X n)) :
    (volume : Measure (X n)).map A.toHomeomorph.toMeasurableEquiv =
      ENNReal.ofReal (|(coordinateMatrix A.toContinuousLinearMap).det|⁻¹) • volume := by
  change (volume : Measure (X n)).map A.toContinuousLinearMap.toLinearMap = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (by rw [← coordinateMatrix_det_eq]; exact coordinateMatrix_det_ne_zero A),
    ← coordinateMatrix_det_eq A.toContinuousLinearMap, abs_inv]

theorem AnnularGreenGerm.linearPullback {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : (MetricField n)}
    (hg : SmoothMetric Ω g) {G : (X n) × (X n) → ℝ} (hG : AnnularGreenGerm Ω g G) (A : (X n) ≃L[ℝ] (X n)) :
    AnnularGreenGerm (A ⁻¹' Ω) (linearPullbackMetric g A) (linearPullbackGreen G A) := by
  let T : Set (X n) := A ⁻¹' Ω
  let E := A.toHomeomorph.toMeasurableEquiv
  let J := |(coordinateMatrix A.toContinuousLinearMap).det|
  have hJ : 0 < J := abs_pos.mpr (coordinateMatrix_det_ne_zero A)
  have hT : IsOpen T := hΩ.preimage A.continuous
  have hmap : MapsTo (fun q : (X n) × (X n) => (A q.1, A q.2)) (OffDiagonal T) (OffDiagonal Ω) :=
    fun q hq => ⟨hq.1, hq.2.1, fun h => hq.2.2 (A.injective h)⟩
  have hdiff : ContDiff ℝ ∞ (fun q : (X n) × (X n) => (A q.1, A q.2)) :=
    (A.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      (A.toContinuousLinearMap.contDiff.comp contDiff_snd)
  refine ⟨hG.1.comp hdiff.contDiffOn hmap, fun q hq => hG.2.1 _ (hmap hq), ?_⟩
  intro y hy
  intro φ hφ hφc hφT hSep
  let Φ : (X n) → ℝ := φ ∘ A.symm
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp A.symm.toContinuousLinearMap.contDiff
  have hΦc : HasCompactSupport Φ := hφc.comp_homeomorph A.symm.toHomeomorph
  have hΦΩ : tsupport Φ ⊆ Ω := by
    rw [show Φ = φ ∘ A.symm.toHomeomorph from rfl, tsupport_comp_eq_preimage φ A.symm.toHomeomorph]
    intro z hz
    have hz' : A (A.symm z) ∈ Ω := hφT hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz'
  have hcomp : Φ ∘ A = φ := funext fun z => congrArg φ (A.symm_apply_apply z)
  have hLap : (laplace g Φ) ∘ A = laplace (linearPullbackMetric g A) φ := by
    funext x
    by_cases hx : x ∈ T
    · have hh := laplace_linearPullback hΩ hg A hΦ.contDiffOn hx
      rw [hcomp] at hh
      exact hh.symm
    · have hz1 : laplace (linearPullbackMetric g A) φ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hφT (tsupport_laplace_subset _ _ h)))
      have hz2 : laplace g Φ (A x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hΦΩ (tsupport_laplace_subset _ _ h)))
      exact hz2.trans hz1.symm
  have hSepOriginal : A y ∉ tsupport (laplace g Φ) := by
    intro hyS
    apply hSep
    rw [← hLap]
    change y ∈ tsupport ((laplace g Φ) ∘ A.toHomeomorph)
    rw [tsupport_comp_eq_preimage]
    exact hyS
  let H (z : (X n)) := G (z, A y) * (-laplace g Φ z) * chartVolume g z
  have hH : (∫ z in Ω, H z) = Φ (A y) :=
    hG.2.2 (A y) hy Φ hΦ hΦc hΦΩ hSepOriginal
  have hchange : (∫ x in T, H (A x)) = J⁻¹ * ∫ z in Ω, H z := by
    have h := (setIntegral_map_equiv (μ := (volume : Measure (X n))) E H Ω).symm
    rw [map_volume_linearChart, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hJ.le), smul_eq_mul] at h
    exact h
  calc
    _ = ∫ x in T, J * H (A x) := by
      apply setIntegral_congr_fun hT.measurableSet
      intro x hx
      have hLaplace := laplace_linearPullback hΩ hg A hΦ.contDiffOn (show A x ∈ Ω from hx)
      rw [hcomp] at hLaplace
      change linearPullbackGreen G A (x,y) * (-laplace (linearPullbackMetric g A) φ x) *
        chartVolume (linearPullbackMetric g A) x = _
      rw [linearPullbackGreen, hLaplace, linearPullbackMetric_volume]
      dsimp [J, H]
      ring
    _ = Φ (A y) := by rw [integral_const_mul, hchange, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul, hH]
    _ = φ y := congrArg φ (A.symm_apply_apply y)


end WeightedCalderon.GreenSource
end
