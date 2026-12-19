module
public import OriginalHolderNonlinearModel
public import ActualEntireClosureNoncriticalScalarTensor
/-! The original nonlinear background constructs a genuine global smooth
SPD linearized matrix, with exact original coefficient equality at EVERY
closed-domain point. No tensor/ellipticity/model certificate is input.
Codex AI; the previously proved source tensor extension is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolderBackground_gradient_nonzero_closure
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g) :
    ∀ x∈closure (D.carrier : Set E),gradient B.psi x≠0 := by
  intro x hx hz
  have hPositive : 0<∑ i : Fin (m+1),(gradient B.psi x i)^2 := by
    simpa only [B.scalar_gradient] using B.positive ⟨x,hx⟩
  simpa [hz] using hPositive

theorem originalHolderBackground_exists_actual_global_linearized_matrix
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ) (hp : 1<p)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g) :
    ∃ A : CalderonN.MetricField (m+1),
      CalderonN.SmoothMetric univ A ∧
      EqOn A (ConductivityMetric.linearizedConductivity p gamma (gradient B.psi))
        (closure (D.carrier : Set E)) := by
  obtain ⟨O,V,Psi,A,c,hO,hKO,hPsi,hPsic,hValue,hGradient,hNonzero,
      hV,hKV,hVO,hA,hMatch,hRest⟩ :=
    exists_actual_global_linearized_tensor_on_entire_original_closure
      D p hp gamma hgamma B.psi (B.smooth.of_le (by simp)) B.smooth.contDiffOn
      (originalHolderBackground_gradient_nonzero_closure D a p gamma fBoundary u g B)
  exact ⟨A,hA,hMatch⟩

end WeightedCalderon.HolderBanach
end
