module
public import LinearizedConductivityMetric
public import ActualFiniteMatrixLopFormula
public import FullHolderOpenDomainLocality
/-! The literal original linearized flux divergence equals the literal
coordinate matrix operator on any true matching open room. This uses
the actual CLM coordinate action and derivative germs, with no PDE or
extra smoothness certificate. All dimensions are retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped Gradient
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n : ℕ}
local notation "E" => Space n

theorem actual_linearized_pflux_divergence_eq_matrix_Lop
    (U : Set E) (hU : IsOpen U) (p : ℝ)
    (gamma : E → ℝ) (G : E → E)
    (A : Fin n → Fin n → E → ℝ)
    (hA : ∀ x∈U,∀ i j : Fin n,A i j x=LinearizedLocal.coefficient p gamma G i j x)
    (H : E → ℝ) :
    ∀ x∈U,PDE.divergence (fun y => fluxDerivative p (gamma y) (G y) (gradient H y)) x=
      CalderonN.Elliptic.Lop A H x := by
  let Q : E → E := fun y => WithLp.toLp 2
    (fun i => ∑ j : Fin n,A i j y*PDE.partialDeriv j H y)
  have hFlux : EqOn (fun y => fluxDerivative p (gamma y) (G y) (gradient H y)) Q U := by
    intro y hy
    ext i
    change fluxDerivative p (gamma y) (G y) (gradient H y) i=
      ∑ j : Fin n,A i j y*PDE.partialDeriv j H y
    rw [NonlinearRegularity.clm_apply_eq_matrix_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hA y hy i j,PDE.gradient_apply_eq_partialDeriv]
    rfl
  intro x hx
  exact (actual_divergence_eq_of_eqOn_open U hU _ Q hFlux hx).trans rfl

end WeightedCalderon.HolderBanach
end
