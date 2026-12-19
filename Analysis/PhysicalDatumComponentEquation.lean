module

public import CappedGlobalDivergenceSystem
public import NativeSmoothDatumShift

/-!
# Actual physical vector load after subtracting the smooth datum

The scalar L2 derivative load and the genuine matrix times the datum
Hessian form a true finite family of L2 vector loads. Literal H1 form
linearity proves the component equation for the SAME original-minus-datum
state. This is physical-coordinate algebra, with no autonomous curved
nonlinear PDE assertion and no derivative of the scalar source.
Author: Codex AI; reuse PDEAtlas Team Apache-2.0
native L-infinity multiplication/L2 matrix form and genuine datum H2 graph.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 def physicalComponentDatumLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (k : Fin n) (H : WkpSpaceOn n 1 2 Ω) (j : Fin n) : DerivLp n 2 Ω :=
    (if j=k then f else 0)+∑ l : Fin n,
      multiplicationCoefficientOperator B j l (wkpCoordinateCLM (singleDerivIndex n l) H)

 theorem physicalComponentDatumLoad_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (k : Fin n) (H : WkpSpaceOn n 1 2 Ω) :
    ∀ᵐ x ∂domainMeasure n Ω,∀ j,
      physicalComponentDatumLoad B f k H j x=
        (if j=k then f x else 0)+∑ l : Fin n,B j l x*wkpCoordinateCLM (singleDerivIndex n l) H x := by
  classical
  have hδ (j : Fin n) :
      ((if j=k then f else 0 : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => if j=k then f x else 0 := by
    by_cases hj : j=k
    · simp only [hj,ite_true]
      exact Filter.EventuallyEq.rfl
    · filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)] with x hx
      simpa only [hj,ite_false,Pi.zero_apply] using! hx
  have hs (j : Fin n) := Lp.coeFn_fun_finsetSum Finset.univ
    (fun l : Fin n => multiplicationCoefficientOperator B j l (wkpCoordinateCLM (singleDerivIndex n l) H))
  have hm (j l : Fin n) := multiplicationCoefficientOperator_apply_ae B j l
    (wkpCoordinateCLM (singleDerivIndex n l) H)
  have ha (j : Fin n) := Lp.coeFn_add (if j=k then f else 0)
    (∑ l : Fin n,multiplicationCoefficientOperator B j l (wkpCoordinateCLM (singleDerivIndex n l) H))
  filter_upwards [ae_all_iff.2 hδ,ae_all_iff.2 hs,ae_all_iff.2 ha,
    ae_all_iff.2 (fun j => ae_all_iff.2 (hm j))] with x hd hs ha hm j
  change ((if j=k then f else 0)+∑ l : Fin n,
      multiplicationCoefficientOperator B j l (wkpCoordinateCLM (singleDerivIndex n l) H)) x=_
  rw [ha j]
  simp only [Pi.add_apply]
  rw [hd j,hs j]
  congr 1
  exact Finset.sum_congr rfl fun l _ => hm j l

 theorem physicalComponentDatumLoad_vector_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (k : Fin n) (w H : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) w v= -⟪f,derivCoordCLM k v⟫) :
    ∀ v : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) (w-H) v=
        -(∑ j,⟪physicalComponentDatumLoad B f k H j,derivCoordCLM j v⟫) := by
  classical
  intro v
  have hdelta : (∑ j : Fin n,⟪(if j=k then f else 0 : DerivLp n 2 Ω),derivCoordCLM j v⟫)=
      ⟪f,derivCoordCLM k v⟫ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      simp only [hjk,ite_false,inner_zero_left]
    · simp
  have hload : (∑ j,⟪physicalComponentDatumLoad B f k H j,derivCoordCLM j v⟫)=
      ⟪f,derivCoordCLM k v⟫+interiorVariableCoeffForm (multiplicationCoefficientOperator B) H v := by
    simpa only [physicalComponentDatumLoad,inner_add_left,Finset.sum_add_distrib,sum_inner,
      interiorVariableCoeffForm_apply] using!
      congrArg (fun r : ℝ => r+interiorVariableCoeffForm (multiplicationCoefficientOperator B) H v) hdelta
  rw [map_sub,sub_apply,hweak v,hload]
  ring

end WeightedCalderon.CriticalRegularity
