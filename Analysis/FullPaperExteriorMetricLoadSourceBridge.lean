module
public import FullPaperExteriorClosedJetHilbertSpace
public import MetricVolumeL2Load
/-! One bounded true metric-volume load on the actual ENTIRE closed exterior
jet space, before every rough source and test. Genuine smooth SPD density
bounds are constructed on the bounded open set. No load or norm certificate
is supplied. Codex AI; attributed metric-density normalizer and
Mathlib Hilbert dual/base-coordinate projections are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.PhysicalExterior
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_exteriorJet_metric_L2_load {m : ℕ}
    (Ω : Opens (Space (m+1)))
    (hΩ : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (hg : SmoothPositiveMatrix univ g) :
    ∃ Load : Lp ℝ 2 (metricVolumeMeasure (Ω : Set (Space (m+1))) g) →L[ℝ]
        StrongDual ℝ (exteriorJetSpace Ω A S).toSubmodule,
      ∀ (F : Lp ℝ 2 (metricVolumeMeasure (Ω : Set (Space (m+1))) g))
        (j : (exteriorJetSpace Ω A S).toSubmodule),
        Integrable (fun x => F x*hkBase (exteriorJetReadout Ω A S j) x)
          (metricVolumeMeasure (Ω : Set (Space (m+1))) g) ∧
        Load F j=∫ x,F x*hkBase (exteriorJetReadout Ω A S j) x
          ∂metricVolumeMeasure (Ω : Set (Space (m+1))) g := by
  let J := exteriorJetSpace Ω A S
  let μ := domainMeasure Ω
  let ν := metricVolumeMeasure (Ω : Set (Space (m+1))) g
  obtain ⟨N,_hN,hPair⟩ := exists_metric_volume_L2_load_normalizer Ω hΩ g hg
  let E : J.toSubmodule →L[ℝ] Lp ℝ 2 μ :=
    (PiLp.proj (2 : ENNReal) (fun _ : JetIndex (m+1) 1 => Lp ℝ 2 μ)
      (jetBaseIndex (m+1) 1)).comp J.toSubmodule.subtypeL
  let P := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).toContinuousLinearEquiv.toContinuousLinearMap
  let Load : Lp ℝ 2 ν →L[ℝ] StrongDual ℝ J.toSubmodule :=
    ((ContinuousLinearMap.compL ℝ J.toSubmodule (Lp ℝ 2 μ) ℝ).flip E).comp (P.comp N)
  refine ⟨Load,?_⟩
  intro F j
  have h := hPair F (E j)
  have hBase : (E j : Space (m+1)→ℝ)=hkBase (exteriorJetReadout Ω A S j) := rfl
  refine ⟨?_,?_⟩
  · simpa only [hBase] using! h.1
  · change ⟪N F,E j⟫_ℝ=_
    calc
      _ = ∫ x,N F x*(E j) x ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          simp only [RCLike.inner_apply,conj_trivial,mul_comm])
      _ = ∫ x,F x*(E j) x ∂ν := h.2
      _ = _ := by rw [hBase]

end PalomarPaper
end
