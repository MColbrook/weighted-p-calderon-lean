module
public import FiniteOrderActualHolderComposition
public import PDE.FDeriv.Operators
public import ActualFiniteTangentStateBaseline

/-! REAL scalar coordinates of an actual finite-gradient reading, with
actual top jets and the ORIGINAL native tangent-state base on the genuine
OPEN room. This constructs the old scalar theta_t=Gh_t for higher linear
gain; no separately carried theta family or native gradient certificate.
Codex AI; attributed actual finite CLM composition,
true measure restriction and literal gradient/partial identity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_native_tangent_coordinate_scalar_reading
    {n : ℕ} {Ω O : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hO : IsOpen O) (k : ℕ) (t : Fin n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hConv : Convex ℝ K)
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (Gh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hGh : ContDiff ℝ k Gh) (CG a : ℝ≥0) (ha : a≤1)
    (hTop : HolderOnWith CG a (iteratedFDeriv ℝ k Gh) K)
    (hRead : EqOn Gh (gradient w) (Ω∩O))
    (T : WkpSpaceOn n 1 2 Ω)
    (hBase : (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] PDE.partialDeriv t w) :
    ∃ Cθ : ℝ≥0,
      ContDiff ℝ k (fun x => Gh x t) ∧
      HolderOnWith Cθ a (iteratedFDeriv ℝ k (fun x => Gh x t)) K ∧
      (wkpBaseCoordinateCLM T : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩O)] fun x => Gh x t := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj t
  obtain ⟨Cθ,hθTop⟩ := exists_actual_finite_order_comp_top_jet_holder
    k K hK hConv Gh L hGh L.contDiff CG a ha hTop
  have hθ : ContDiff ℝ k (fun x => Gh x t) := L.contDiff.comp hGh
  have hSub : domainMeasure n (Ω∩O)≤domainMeasure n Ω :=
    domainMeasure_le inter_subset_left
  refine ⟨Cθ,hθ,hθTop,?_⟩
  filter_upwards [hBase.filter_mono (ae_mono hSub),
    ae_restrict_mem (hΩ.inter hO).measurableSet] with x hx hxD
  exact hx.trans ((PDE.gradient_apply_eq_partialDeriv w x t).symm.trans
    (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v t) (hRead hxD)).symm)

end WeightedCalderon.CriticalRegularity
