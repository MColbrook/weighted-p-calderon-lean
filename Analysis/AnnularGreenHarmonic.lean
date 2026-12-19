module
public import AnnularGreenGerm
public import Proof.CalderonN.GreenWeak

/-! Actual classical off-pole equations derived from the genuine ANNULAR Green test law. Reuses pinned BSD-3-Clause OpenAICalderon GreenWeak harmonic_left/right proof bodies, adding only the true support-of-Laplacian separation. No column L1. New adaptation Codex AI. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN Set Filter MeasureTheory
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ}

theorem AnnularGreenGerm.harmonic_left {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : (MetricField n)}
    (hg : SmoothMetric Ω g) {G : (X n) × (X n) → ℝ} (hG : AnnularGreenGerm Ω g G) {y : (X n)} (hy : y ∈ Ω) :
    Harmonic (Ω \ {y}) g (fun x => G (x, y)) := by
  let U := Ω \ {y}
  let f (x : (X n)) := G (x, y)
  let D (x : (X n)) := chartVolume g x * laplace g f x
  have hU : IsOpen U := hΩ.sdiff isClosed_singleton
  have hUΩ : U ⊆ Ω := sdiff_subset
  have hgU : SmoothMetric U g := ⟨fun i j => (hg.1 i j).mono hUΩ, fun x hx => hg.2 x (hUΩ hx)⟩
  have hf : ContDiffOn ℝ ∞ f U :=
    hG.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx => ⟨hx.1, hy, hx.2⟩)
  have hD : ContDiffOn ℝ ∞ D U := by
    have hs : ContDiffOn ℝ ∞ (fun x => ∑ i, coordDeriv i (fun z => divergenceFlux g f z i) x) U :=
      ContDiffOn.sum fun i _ => contDiffOn_coordDeriv (contDiffOn_divergenceFlux hU hgU hf i) hU i
    exact hs.congr fun x hx => chartVolume_mul_laplace_eq_divergence hU hgU hf hx
  have htests (φ : (X n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφU : tsupport φ ⊆ U) :
        ∫ x, φ x • D x = 0 := by
    have hφΩ := hφU.trans hUΩ
    have hzero : φ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (hφU h).2 (mem_singleton y))
    have hSep : y ∉ tsupport (laplace g φ) :=
      fun h => (hφU (tsupport_laplace_subset g φ h)).2 (mem_singleton y)
    have htest := hG.2.2 y hy φ hφ hφc hφΩ hSep
    rw [hzero, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz : laplace g φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        hx (hφΩ (tsupport_laplace_subset g φ h)))
      simp only [hz, neg_zero, mul_zero, zero_mul])] at htest
    have hzero' : (∫ x, f x * laplace g φ x * chartVolume g x) = 0 := by
      change (∫ x, f x * (-laplace g φ x) * chartVolume g x) = 0 at htest
      simpa only [mul_neg, neg_mul, integral_neg, neg_eq_zero] using htest
    change (∫ x, φ x * D x) = 0
    exact (integral_laplace_symmetric_of_compact_test hU hgU hf hφ hφc hφU).symm.trans hzero'
  have hAE : D =ᵐ[(volume : Measure (X n)).restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hD.continuousOn.locallyIntegrableOn hU.measurableSet) htests)
  have he : EqOn D 0 U := Measure.eqOn_open_of_ae_eq hAE hU hD.continuousOn continuousOn_const
  refine ⟨hf, fun x hx => ?_⟩
  have hz : D x = 0 := he hx
  exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.2 (hgU.2 x hx).det_pos).ne'

theorem AnnularGreenGerm.harmonic_right {Ω : Set (X n)} (hΩ : IsOpen Ω) {g : (MetricField n)}
    (hg : SmoothMetric Ω g) {G : (X n) × (X n) → ℝ} (hG : AnnularGreenGerm Ω g G) {x : (X n)} (hx : x ∈ Ω) :
    Harmonic (Ω \ {x}) g (fun y => G (x, y)) := by
  have hU : IsOpen (Ω \ {x}) := hΩ.sdiff isClosed_singleton
  have he : EqOn (fun y => G (x, y)) (fun y => G (y, x)) (Ω \ {x}) := fun y hy =>
    hG.2.1 _ ⟨hx, hy.1, fun h => hy.2 (mem_singleton_iff.mpr h.symm)⟩
  have hL := hG.harmonic_left hΩ hg hx
  exact ⟨hL.1.congr he, fun y hy =>
    (laplace_congrOn hU (fun _ _ => rfl) he hy).trans (hL.2 y hy)⟩


end WeightedCalderon.GreenSource
end
