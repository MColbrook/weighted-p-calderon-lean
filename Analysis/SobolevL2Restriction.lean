module

public import PDE.Spaces.Sobolev.GraphSpace.Operators.ExponentRestriction
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness
public import PDE.Analysis.Normed.Operator.InjectiveLift

/-! Genuine L2 observation of a higher-exponent Sobolev graph on finite measure.
The real exponent-restriction map preserves representatives. Weak derivative
uniqueness proves its scalar base injective on open domains. Consequently
proved pointwise Sobolev membership lifts any bounded L2 operator to a genuine
bounded Sobolev operator. Reuse: pinned PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258, ExponentRestriction, BaseInjectivity,
Completeness and InjectiveLift. New assembly: Codex AI.
No analytic regularity conclusion is postulated as a structure field. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

variable {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ENNReal}
variable [Fact (1 ≤ p)] [IsFiniteMeasure (domainMeasure n Ω)]

def sobolevL2Base (hp : (2 : ENNReal) ≤ p) :
    W^{k,p}(Ω) →L[ℝ] DerivLp n 2 Ω :=
  (wkpBaseCoordinateCLM (m := k) (p := 2) (Ω := Ω)).comp
    (lowerExponentOfFiniteMeasureCLM (n := n) (k := k) (Ω := Ω) hp)

theorem sobolevL2Base_apply_ae (hp : (2 : ENNReal) ≤ p) (U : W^{k,p}(Ω)) :
    (sobolevL2Base hp U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] baseRepresentative U :=
  lowerExponentOfFiniteMeasure_apply_ae hp U (baseIndex n k)

theorem sobolevL2Base_injective (hΩ : IsOpen Ω) (hp : (2 : ENNReal) ≤ p) :
    Function.Injective (sobolevL2Base (n := n) (k := k) (Ω := Ω) hp) := by
  intro U V h
  apply wkpBaseCoordinateCLM_injective hΩ
  apply Lp.ext
  have he : (sobolevL2Base hp U : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] (sobolevL2Base hp V : EuclideanSpace ℝ (Fin n) → ℝ) :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : DerivLp n 2 Ω => (f : EuclideanSpace ℝ (Fin n) → ℝ)) h)
  exact (sobolevL2Base_apply_ae hp U).symm.trans
    (he.trans (sobolevL2Base_apply_ae hp V))

theorem exists_sobolevLift_from_base_membership
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hΩ : IsOpen Ω) (hp : (2 : ENNReal) ≤ p) (T : E →L[ℝ] DerivLp n 2 Ω)
    (hreg : ∀ f : E, ∃ U : W^{k,p}(Ω),
      baseRepresentative U =ᵐ[domainMeasure n Ω] (T f : EuclideanSpace ℝ (Fin n) → ℝ)) :
    ∃ L : E →L[ℝ] W^{k,p}(Ω), (sobolevL2Base hp).comp L = T := by
  apply ContinuousLinearMap.exists_lift_of_injective
    (sobolevL2Base hp) T (sobolevL2Base_injective hΩ hp)
  intro f
  obtain ⟨U,hU⟩ := hreg f
  refine ⟨U,?_⟩
  apply Lp.ext
  exact (sobolevL2Base_apply_ae hp U).trans hU

end WeightedCalderon.SobolevLift
end
