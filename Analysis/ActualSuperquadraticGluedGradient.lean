module
public import ActualSuperquadraticTensorLift
public import SobolevCutoffLocality
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! Identification of the TRUE weighted gradient of a genuine glued H1 field.
On an actual open interior window where the real cutoff is one, exact
Sobolev graph restriction and the actual completed tensor-gradient identities
give A^(1/2) grad G = K q + z. This is ordinary graph/pointwise linear
algebra, using the literal DATA lift K; no metric/PDE conclusion is assumed.
The source-only completed coupling factory supplies these concrete identities.
Codex AI; checked restriction/locality, pointwise
tensor lift and earlier actual completion proofs are attributed and reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem actual_superquadratic_glued_weighted_gradient
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (W : Opens (Space (m+1))) (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (hone : EqOn χ (fun _ => 1) (W : Set (Space (m+1))))
    (V : Set (Space (m+1))) (R : HkSpaceOn (m+1) 1 V)
    (T : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (G : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (F : BoundaryData D 2)
    (z : Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier))
    (hT : (wkpGradientCLM T : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
        wkpGradientCLM R)
    (hR : (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM R x))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
        (z : Space (m+1) → Space (m+1)))
    (hD : restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (Space (m+1)))) G =
        compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
          (physicalHilbertLifting D F)+T) :
    (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM G x))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
        fun x => actualSuperquadraticBoundaryLift D hp γ a hγ ha F x+z x := by
  let L := physicalHilbertLifting D F
  let C := compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc L
  have hχSmall := wkpGradientCLM_restrictCLM_ae W.isOpen.measurableSet hWD C
  have hLSmall := wkpGradientCLM_restrictCLM_ae W.isOpen.measurableSet hWD L
  have hχeq := restrict_scalarMultiplier_eq D.carrier W hWD χ hχ hχc hone L
  change restrictCLM W.isOpen.measurableSet hWD C =
    restrictCLM W.isOpen.measurableSet hWD L at hχeq
  rw [hχeq] at hχSmall
  have hχGrad := hχSmall.symm.trans hLSmall
  have hDGrad := wkpGradientCLM_restrictCLM_ae D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) G
  rw [hD,map_add] at hDGrad
  have hDGradW := ae_restrict_of_ae_restrict_of_subset hWD hDGrad
  have hAddW := ae_restrict_of_ae_restrict_of_subset hWD
    (Lp.coeFn_add (wkpGradientCLM C) (wkpGradientCLM T))
  have hG := Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hDGradW) hAddW
  have hK := ae_restrict_of_ae_restrict_of_subset hWD
    (actualSuperquadraticBoundaryLift_apply_ae D hp γ a hγ ha F)
  filter_upwards [hG,hχGrad,hT,hR,hK] with x hg hc ht hr hk
  have hgrad : wkpGradientCLM G x=wkpGradientCLM L x+wkpGradientCLM R x :=
    hg.trans (congrArg₂ (fun v w : Space (m+1) => v+w) hc ht)
  calc
    tensorSqrt p (γ x) (a x) (wkpGradientCLM G x) =
        tensorSqrt p (γ x) (a x) (wkpGradientCLM L x+wkpGradientCLM R x) :=
      congrArg (tensorSqrt p (γ x) (a x)) hgrad
    _ = tensorSqrt p (γ x) (a x) (wkpGradientCLM L x)+
        tensorSqrt p (γ x) (a x) (wkpGradientCLM R x) :=
      map_add (tensorSqrt p (γ x) (a x)) _ _
    _ = actualSuperquadraticBoundaryLift D hp γ a hγ ha F x+z x :=
      congrArg₂ (fun v w : Space (m+1) => v+w) hk.symm hr

end WeightedCalderon.PhysicalExterior
