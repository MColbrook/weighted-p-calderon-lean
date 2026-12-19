module
public import OriginalHolderActualMatrixOperator
public import OriginalHolderLinearizedSmoothMatrix
public import OriginalHolderNonlinearBaselineConstruction
public import ActualSmoothHolderMatrixReadings
public import ActualSmoothDomainFullHolderDirichletInverse
/-! The ACTUAL derivative of the original nonlinear map is a genuine
Banach isomorphism. The global SPD model, all actual Holder coefficients,
native variational inverse and Schauder readings are CONSTRUCTED from
original smooth positive noncritical data. The final root also constructs
the full baseline from the original weak state/trace, so no baseline,
coefficient, inverse or solver certificate is a caller premise.
Codex AI; Root's source Dirichlet isomorphism and Boundary's same-alpha
Hessian/coefficient factories are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped NNReal ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem originalHolderPartialDerivative_isInvertible_of_original_background
    (D : SmoothBoundedDomain (m+1)) (alpha : ℝ≥0)
    (halpha0 : 0<alpha) (halpha1 : alpha<1)
    (p : ℝ) (hp : 1<p)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (B : OriginalHolderNonlinearBackground D (alpha : ℝ) p gamma fBoundary u g) :
    (originalHolderPartialDerivative D (alpha : ℝ) p gamma fBoundary u g B).IsInvertible := by
  let G := Classical.choose (originalHolderBackground_exists_actual_global_linearized_matrix
    D (alpha : ℝ) p hp gamma fBoundary u g hgamma B)
  have hGData := Classical.choose_spec
    (originalHolderBackground_exists_actual_global_linearized_matrix
      D (alpha : ℝ) p hp gamma fBoundary u g hgamma B)
  have hEntries := exists_actual_smooth_holder_matrix_readings
    D G hGData.1 alpha halpha0 halpha1
  let Ar := Classical.choose hEntries
  let dAr := Classical.choose (Classical.choose_spec hEntries)
  have hRead := Classical.choose_spec (Classical.choose_spec hEntries)
  have hA : ∀ i j : Fin (m+1),ContDiff ℝ 1 (fun x => G x i j) :=
    fun i j => (contDiffOn_univ.mp (hGData.1.1 i j)).of_le (by simp)
  have hMatching : ∀ x∈(D.carrier : Set E),∀ i j : Fin (m+1),
      G x i j=LinearizedLocal.coefficient p gamma (gradient B.psi) i j x := by
    intro x hx i j
    exact congrArg (fun A : CalderonN.Mat (m+1) => A i j)
      (hGData.2 (subset_closure hx))
  have hEq := originalHolderPartialDerivative_eq_actual_matrix_operator
    D (alpha : ℝ) p gamma fBoundary u g hgamma B
    Ar dAr (fun i j x => G x i j) hA hRead.1 hRead.2 hMatching
  have hInvertible := actual_smooth_domain_fullHolder_dirichlet_isInvertible
    D (originalHolderClosureRetraction D)
    (fun x hx => originalHolderClosureRetraction_coe D hx)
    alpha halpha0 halpha1 G hGData.1 Ar dAr hRead.1 hRead.2
  have hProp := congrArg
    (fun L : OriginalHolderZero D (alpha : ℝ) →L[ℝ] OriginalHolderScalar D (alpha : ℝ) =>
      L.IsInvertible) hEq
  exact hProp.mpr hInvertible

theorem exists_original_holder_background_with_invertible_partial
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (alpha : ℝ≥0) (halpha0 : 0<alpha) (halpha1 : alpha<1)
    (p : ℝ) (hp : 1<p)
    (gamma : E → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (fBoundary : E → ℝ) (hfBoundary : ContDiff ℝ ∞ fBoundary)
    (u : E → ℝ) (g : E → E)
    (hWeak : IsWeakSolution D.carrier p gamma u g)
    (hTrace : SameTrace D.carrier p u fBoundary g (gradient fBoundary))
    (hg : ContinuousOn g (closure (D.carrier : Set E)))
    (hNoncritical : ∀ x∈closure (D.carrier : Set E),g x≠0) :
    ∃ B : OriginalHolderNonlinearBackground D (alpha : ℝ) p gamma fBoundary u g,
      (originalHolderPartialDerivative D (alpha : ℝ) p gamma fBoundary u g B).IsInvertible := by
  have ha0 : 0<(alpha : ℝ) := by exact_mod_cast halpha0
  have ha1 : (alpha : ℝ)<1 := by exact_mod_cast halpha1
  have hBackground := exists_original_holder_nonlinear_background
    D hn p hp (alpha : ℝ) ha0 ha1 gamma hgamma fBoundary hfBoundary
    u g hWeak hTrace hg hNoncritical
  let B := Classical.choice hBackground
  exact ⟨B,originalHolderPartialDerivative_isInvertible_of_original_background
    D alpha halpha0 halpha1 p hp gamma fBoundary u g hgamma B⟩

end WeightedCalderon.HolderBanach
end
