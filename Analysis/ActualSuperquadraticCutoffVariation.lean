module
public import ActualSuperquadraticCutoffRecovery

/-! One genuine H01 variation simultaneously gives the exact DATA weighted
field and the exact physical cutoff graph. This is stronger than separately
choosing variations from their cost or their trace. Codex AI
Codex AI; actual physical trace-kernel, bounded tensor lift
and the just-proved dense H01 cutoff recovery are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_superquadratic_H1_cutoff_variation
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      HkSpaceOn (m+1) 1 V)
    (hi : let b := actualContinuousSourceBounds D p γ a hγ ha
      ∀ ψ : SmoothTest D.carrier,
        I (testEmbedding D b.upper hp b.upper_nonneg γ a b.weight_measurable
          b.weight_nonneg b.weight_upper b.field_memLp ψ)=testRestriction D V hV ψ)
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχV : tsupport χ⊆V)
    (T : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (hT : ∀ z,
      (wkpBaseCoordinateCLM (T z : HkSpaceOn (m+1) 1
        (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => χ x*wkpBaseCoordinateCLM (I z) x)
    (F : BoundaryData D 2)
    (U : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (hU : physicalTraceTwo D U = physicalBoundaryValueTwo D F) :
    ∃ z : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule,
      actualSuperquadraticBoundaryLift D hp γ a hγ ha F + z.val =
        actualSuperquadraticGradient D hp γ a hγ ha U ∧
      compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
          (physicalHilbertLifting D F) +
        (T z : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) =
          compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc U := by
  have hz := (physicalTraceTwo_eq_iff_sub_mem_H10 D U
    (physicalHilbertLifting D F)).mp
      (hU.trans (physicalTraceTwo_lifting D F).symm)
  let W : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
      (D.carrier : Set (Space (m+1))) := ⟨U-physicalHilbertLifting D F,hz⟩
  let z := actualSuperquadraticH10Embedding D hp γ a hγ ha W
  refine ⟨z,?_,?_⟩
  · rw [actualSuperquadraticBoundaryLift_eq_gradient_lifting]
    change actualSuperquadraticGradient D hp γ a hγ ha (physicalHilbertLifting D F) +
      actualSuperquadraticGradient D hp γ a hγ ha
        (U-physicalHilbertLifting D F) = _
    rw [map_sub]
    abel
  · have hrec := actualSuperquadraticCutoffRecovery D hp γ a hγ ha V hV I hi
      χ hχ hχc hχV T hT W
    change compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
        (physicalHilbertLifting D F) +
      (T (actualSuperquadraticH10Embedding D hp γ a hγ ha W) :
        HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))) = _
    rw [hrec]
    change compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
        (physicalHilbertLifting D F) +
      compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
        (U-physicalHilbertLifting D F) = _
    rw [map_sub]
    abel

end WeightedCalderon.PhysicalExterior
