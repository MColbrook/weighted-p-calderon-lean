module

public import BoundaryTraceTruncation
public import NativeUpperTruncation
public import NativeSingleTestEnergy

/-! Actual upper-level boundary test equation.
The true geometric trace constructs H10 membership of a cutoff times
(u-k)+, even when the cutoff crosses the boundary. The original weak
coefficient equation then gives its literal single-test equation with
the original nonzero scalar load. No equation for the truncation against
arbitrary tests, coefficient regularity, or interior support is assumed.
Proof reuse: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi/TruncatedTesting.lean,
interiorVariableCoeffForm_posPart_cutoff; native actual upper-derivative
identity by Codex AI. The true boundary admissibility
and this adaptation are by Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem boundaryUpperState_derivative_ae {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (boundaryUpperState D U k) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x ↦ if k < wkpBaseCoordinateCLM U x then
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  exact CriticalRegularity.nativeUpperTruncation_derivative_ae U k i

 theorem boundary_upper_cutoff_form_eq {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) (k : ℝ)
    (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (v : H¹₀((D.carrier : Set (Space (m+1)))))
    (hv : (v : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) =
      cutoffCLM η (boundaryUpperState D U k)) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v =
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (boundaryUpperState D U k) v := by
  classical
  let T := boundaryUpperState D U k
  simp only [interiorVariableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have hvd : (derivCoordCLM i v : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x ↦ η x*wkpCoordinateCLM (singleDerivIndex (m+1) i) T x +
          PDE.iteratedPartialDeriv [i] η.toFun x*wkpBaseCoordinateCLM T x := by
    change (wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val : Space (m+1) → ℝ) =ᵐ[_] _
    rw [hv]
    exact cutoffCLM_singleDeriv_apply_ae η T i
  filter_upwards [multiplicationCoefficientOperator_apply_ae A i j
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) U),
    multiplicationCoefficientOperator_apply_ae A i j
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) T),
    boundaryUpperState_derivative_ae D U k i,boundaryUpperState_derivative_ae D U k j,
    boundaryUpperState_base_ae D U k,hvd] with x hleft hright hi hj hbase htest
  by_cases hx : k < wkpBaseCoordinateCLM U x
  · simp only [ite_eq_left hx] at hj
    rw [hleft,hright,hj]
  · simp only [ite_eq_right hx] at hi hj
    change wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=0 at hi
    have ht0 : wkpBaseCoordinateCLM T x=0 :=
      hbase.trans (max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)))
    simp only [hi,ht0,mul_zero,add_zero] at htest
    simp only [htest,inner_zero_right]

 theorem exists_boundary_upper_cutoff_equation {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (hU : IsInteriorWeakDivergenceSolution A F U)
    (f : Space (m+1) → ℝ) (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (hUf : (wkpBaseCoordinateCLM U : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    (k : ℝ) (η : SmoothTest (⊤ : Opens (Space (m+1))))
    (hboundary : ∀ x ∈ tsupport (η : Space (m+1) → ℝ) ∩
      frontier (D.carrier : Set (Space (m+1))), f x ≤ k) :
    ∃ v : H¹₀((D.carrier : Set (Space (m+1)))),
      (v : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) =
        cutoffCLM η (boundaryUpperState D U k) ∧
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (boundaryUpperState D U k) v =
        loadFunctional F v := by
  let v : H¹₀((D.carrier : Set (Space (m+1)))) :=
    ⟨cutoffCLM η (boundaryUpperState D U k),
      boundary_cutoff_upperState_mem_H10_of_boundary_bound D U f hf hUf k η hboundary⟩
  refine ⟨v,rfl,?_⟩
  exact (boundary_upper_cutoff_form_eq D A U k η v rfl).symm.trans (hU.equation v)

end WeightedCalderon.WeakProblem
