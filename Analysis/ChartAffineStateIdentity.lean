module

public import ChartSourceAEBounds
public import NativeSmoothDatumShift

/-! Actual chart affine component states equal the original gradient minus datum.
A genuine smooth ambient datum value constructs its actual native gradient
by weak uniqueness; the PDE unknown remains only H1. Actual L2 subtraction
and native gradient rows prove the affine identity. True inverse-chart QMP
and a finite common AE set then identify every localized H1 component on
the actual cutoff-one core. No unknown H2/gradient bound, transported
derivative identity or boundary evaluation is supplied. This is the source
matching needed before applying the pure affine-component annulus.
Reuse attributed actual smooth datum/weak uniqueness, native row and real
chart QMP constructions; new assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_native_affine_gradient_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (U H : WkpSpaceOn n 1 2 Ω)
    (hH : (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f) :
    (wkpGradientCLM (U-H) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] fun x => wkpGradientCLM U x-gradient f x := by
  obtain ⟨G2,hG2,hGrad,hHess⟩ :=
    exists_actual_H2_datum_of_smooth_native_value hΩ hΩb f hf H hH
  have hHgrad : (wkpGradientCLM H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] gradient f := by
    simpa only [hG2] using hGrad
  have hsub : wkpGradientCLM (U-H)=wkpGradientCLM U-wkpGradientCLM H := map_sub _ _ _
  filter_upwards [Lp.coeFn_sub (wkpGradientCLM U) (wkpGradientCLM H),hHgrad] with x hx hh
  rw [hsub,hx]
  change wkpGradientCLM U x-wkpGradientCLM H x=_
  rw [hh]

 theorem actual_chart_affine_components_ae_on_core {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (U H : WkpSpaceOn n 1 2 Ω)
    (hH : (wkpBaseCoordinateCLM H : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f)
    (htrace : U-H ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKt : K ⊆ (A.chart a).target)
    (hξ : ∀ y ∈ K,ξ.toFun y=1)
    (Z : Fin n → WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hZ : ∀ i,(wkpBaseCoordinateCLM (Z i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] fun y =>
        ξ.toFun y*derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn n Ω) ((A.chart a).symm y)) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →∀ i : Fin n,
      wkpBaseCoordinateCLM (Z i) y=
        (wkpGradientCLM U ((A.chart a).symm y)-gradient f ((A.chart a).symm y)) i := by
  have hshift := actual_native_affine_gradient_ae hΩ hΩb f hf U H hH
  have hphysical : ∀ᵐ x ∂domainMeasure n Ω,∀ i : Fin n,
      derivCoordCLM i (⟨U-H,htrace⟩ : H10SpaceOn n Ω) x=
        (wkpGradientCLM U x-gradient f x) i := by
    filter_upwards [hshift,wkpGradientCLM_apply_ae (U-H)] with x hx hrow i
    change wkpCoordinateCLM (singleDerivIndex n i) (U-H) x=_
    exact (hrow i).symm.trans (congrArg (fun q : EuclideanSpace ℝ (Fin n) => q i) hx)
  have hinv := actual_inverse_chart_source_predicate_ae A a _ hphysical
  have hZall := ae_all_iff.2 hZ
  filter_upwards [hinv,hZall] with y hp hz hy i
  rw [hz i,hξ y hy,one_mul]
  exact hp (hKt hy) i

end WeightedCalderon.CriticalRegularity
