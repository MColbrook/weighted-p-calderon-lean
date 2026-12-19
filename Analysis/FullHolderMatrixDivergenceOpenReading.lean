module
public import FullHolderMatrixDivergenceLinearOperator
public import ActualFiniteMatrixLopFormula
public import FullHolderActualScalarJetReadings
/-! The actual matrix Holder CLM has the literal classical matrix
operator reading from ONLY a true scalar value reading on the open
domain. Actual first/second jets are derived from the full closed graph.
This finite adaptation reuses Root's actual matrix product formula and
Native's genuine coordinate-jet uniqueness. No second-jet certificate
at the frontier is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.DistributionRegularity
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem holderMatrixDivergenceCLM_actual_Lop_on_open
    (U : Set E) (hU : IsOpen U) [Nonempty (closure U)]
    (r : E → closure U) (hR : ∀ x∈U,(r x : E)=x) (a : ℝ)
    (Ar dAr : Fin n → Fin n → HolderScalar (closure U) a)
    (A : Fin n → Fin n → E → ℝ) (hA : ∀ i j,ContDiff ℝ 1 (A i j))
    (hAr : ∀ i j (x : closure U),holderScalarValue _ (Ar i j) x=A i j x)
    (hDAr : ∀ i j (x : closure U),
      holderScalarValue _ (dAr i j) x=PDE.partialDeriv i (A i j) x)
    (f : FullHolder2 (closure U) n r U hU a)
    (H : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hRead : EqOn H (fun y => holderScalarValue _ f.val.1 (r y)) U) :
    ∀ x∈U,holderScalarValue (closure U)
      (holderMatrixDivergenceCLM (closure U) n r U hU a Ar dAr f) (r x)=
      CalderonN.Elliptic.Lop A H x := by
  have hJets := fullHolder2_actual_coordinate_jets (closure U) n r U hU a f H hRead
  intro x hx
  have hARead (i j : Fin n) : holderScalarValue _ (Ar i j) (r x)=A i j x :=
    (hAr i j (r x)).trans (congrArg (A i j) (hR x hx))
  have hDARead (i j : Fin n) :
      holderScalarValue _ (dAr i j) (r x)=PDE.partialDeriv i (A i j) x :=
    (hDAr i j (r x)).trans (congrArg (PDE.partialDeriv i (A i j)) (hR x hx))
  rw [holderMatrixDivergenceCLM_value,actual_finite_matrix_Lop_formula A hA H hH x]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hARead i j,hDARead i j,hJets.1 x hx j,hJets.2 x hx j i]

end WeightedCalderon.HolderBanach
end
