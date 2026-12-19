module

public import PDE.Elliptic.Variational.DivergenceForm

/-! Genuine L2 flux rows for an arbitrary native H1 state and measurable
L-infinity matrix. No derivative or continuity of the coefficient matrix
is assumed. Actual Lp multiplication and finite sums give the literal AE
row formula and exactly the existing native variational form.
Reuse PDEAtlas Team Apache-2.0 multiplicationCoefficientOperator and actual
native variational form; new assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

 def actualMatrixFlux {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω) (i : Fin n) :
    DerivLp n 2 Ω :=
  ∑ j : Fin n,multiplicationCoefficientOperator B i j (wkpCoordinateCLM (singleDerivIndex n j) U)

 theorem actualMatrixFlux_ae {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω) :
    ∀ᵐ x ∂domainMeasure n Ω,∀ i : Fin n,
      actualMatrixFlux B U i x=∑ j : Fin n,B i j x*wkpCoordinateCLM (singleDerivIndex n j) U x := by
  have hs := ae_all_iff.2 (fun i : Fin n => Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin n => multiplicationCoefficientOperator B i j (wkpCoordinateCLM (singleDerivIndex n j) U)))
  have hm := ae_all_iff.2 (fun i : Fin n => ae_all_iff.2 (fun j : Fin n =>
    multiplicationCoefficientOperator_apply_ae B i j (wkpCoordinateCLM (singleDerivIndex n j) U)))
  filter_upwards [hs,hm] with x hsx hmx i
  change (∑ j : Fin n,multiplicationCoefficientOperator B i j (wkpCoordinateCLM (singleDerivIndex n j) U)) x=_
  rw [hsx i]
  exact Finset.sum_congr rfl (fun j _ => hmx i j)

 theorem actualMatrixFlux_pairing_eq_form {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (U : WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω) :
    (∑ i : Fin n,⟪actualMatrixFlux B U i,derivCoordCLM i v⟫_ℝ)=
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v := by
  simp only [actualMatrixFlux,interiorVariableCoeffForm_apply,sum_inner]

end WeightedCalderon.CriticalRegularity
