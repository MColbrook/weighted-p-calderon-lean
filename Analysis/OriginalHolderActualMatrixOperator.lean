module
public import OriginalHolderNonlinearDerivativeIdentification
public import ActualLinearizedFluxMatrixDivergence
public import FullHolderMatrixDivergenceOpenReading
public import FullHolderZeroMatrixOperatorApplication
/-! The ACTUAL second-variable Frechet derivative equals the ACTUAL
bounded zero-frontier matrix Dirichlet CLM, when its actual coefficients
are the original DJ tensor. This is operator equality on the ENTIRE
full C2alpha zero space, not a formal pointwise candidate. Every jet
reading is derived from a constructed C2 representative. The smooth
SPD model and its Holder entries are constructed in separate genuine
source factories, then instantiated in the final original-data theorem.
Codex AI; Root's literal matrix CLM and finite product rule are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolderPartialDerivative_eq_actual_matrix_operator
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (Ar dAr : Fin (m+1) → Fin (m+1) → OriginalHolderScalar D a)
    (A : Fin (m+1) → Fin (m+1) → E → ℝ)
    (hA : ∀ i j,ContDiff ℝ 1 (A i j))
    (hAr : ∀ i j (x : closure (D.carrier : Set E)),
      holderScalarValue _ (Ar i j) x=A i j x)
    (hDAr : ∀ i j (x : closure (D.carrier : Set E)),
      holderScalarValue _ (dAr i j) x=PDE.partialDeriv i (A i j) x)
    (hMatch : ∀ x∈(D.carrier : Set E),∀ i j : Fin (m+1),
      A i j x=LinearizedLocal.coefficient p gamma (gradient B.psi) i j x) :
    originalHolderPartialDerivative D a p gamma fBoundary u g B=
      holderZeroMatrixDivergenceCLM (closure (D.carrier : Set E)) (m+1)
        (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
        {x | (x : E)∈frontier (D.carrier : Set E)} Ar dAr := by
  apply ContinuousLinearMap.ext
  intro v
  let H := Classical.choose (originalHolderZero_actual_compact_C2_reading D a v)
  have hData := Classical.choose_spec (originalHolderZero_actual_compact_C2_reading D a v)
  have hRead : EqOn H
      (fun y => holderScalarValue (closure (D.carrier : Set E)) v.val.val.1
        (originalHolderClosureRetraction D y)) (D.carrier : Set E) := by
    intro y hy
    have h := hData.2.2.1 (originalHolderClosureRetraction D y)
    exact (congrArg H (originalHolderClosureRetraction_coe D hy)).symm.trans h
  have hPartial := actual_original_holder_partial_derivative_spatial_reading
    D a p gamma fBoundary u g hgamma B v H hData.1 hData.2.2.1
  have hMatrix := holderMatrixDivergenceCLM_actual_Lop_on_open
    (D.carrier : Set E) D.carrier.isOpen (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx) a
    Ar dAr A hA hAr hDAr v.val H hData.1 hRead
  have hLop := actual_linearized_pflux_divergence_eq_matrix_Lop
    (D.carrier : Set E) D.carrier.isOpen p gamma (gradient B.psi) A hMatch H
  apply sub_eq_zero.mp
  refine holderScalar_eq_zero_of_interior_reading
    (D.carrier : Set E) (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx) a
    (originalHolderPartialDerivative D a p gamma fBoundary u g B v-
      holderZeroMatrixDivergenceCLM (closure (D.carrier : Set E)) (m+1)
        (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
        {x | (x : E)∈frontier (D.carrier : Set E)} Ar dAr v) ?_
  intro x hx
  change holderScalarValue (closure (D.carrier : Set E))
      (originalHolderPartialDerivative D a p gamma fBoundary u g B v)
        (originalHolderClosureRetraction D x)-
    holderScalarValue (closure (D.carrier : Set E))
      (holderZeroMatrixDivergenceCLM (closure (D.carrier : Set E)) (m+1)
        (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
        {x | (x : E)∈frontier (D.carrier : Set E)} Ar dAr v)
        (originalHolderClosureRetraction D x)=0
  apply sub_eq_zero.mpr
  exact (hPartial x hx).trans ((hLop x hx).trans ((hMatrix x hx).symm.trans
    (congrArg (fun q : OriginalHolderScalar D a =>
      holderScalarValue (closure (D.carrier : Set E)) q (originalHolderClosureRetraction D x))
      (holderZeroMatrixDivergenceCLM_apply (closure (D.carrier : Set E)) (m+1)
        (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
        {x | (x : E)∈frontier (D.carrier : Set E)} Ar dAr v)).symm))

end WeightedCalderon.HolderBanach
end
