module
public import OriginalHolderDirichletParameterBranch
public import NoncriticalDirichlet
/-! Source-only original parameter branches. First construct the full
baseline from the ORIGINAL weak state and trace. Then construct a
noncritical fixed smooth datum directly from the original positive
weight. No seed, baseline, inverse or branch certificate is input.
The existing noncritical Dirichlet construction is reused with attribution.
Codex AI. -/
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

theorem exists_original_holder_parameter_branch
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (alpha : NNReal) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (p : ℝ) (hp : 1 < p)
    (gamma : E → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma)
    (fBoundary : E → ℝ) (hfBoundary : ContDiff ℝ ∞ fBoundary)
    (u : E → ℝ) (g : E → E)
    (hWeak : IsWeakSolution D.carrier p gamma u g)
    (hTrace : SameTrace D.carrier p u fBoundary g (gradient fBoundary))
    (hg : ContinuousOn g (closure (D.carrier : Set E)))
    (hNoncritical : ∀ x∈closure (D.carrier : Set E),g x≠0) :
    ∃ (B : OriginalHolderNonlinearBackground D (alpha : ℝ) p gamma fBoundary u g)
      (Gamma : OriginalHolder1 D (alpha : ℝ) → E → ℝ) (m0 : ℝ)
      (S : OriginalHolder1 D (alpha : ℝ) → OriginalHolderZero D (alpha : ℝ))
      (W : Set (OriginalHolder1 D (alpha : ℝ))),
      OriginalHolderParameterBranch D (alpha : ℝ) p gamma fBoundary u g
        B Gamma m0 S W := by
  have hB := exists_original_holder_background_with_invertible_partial
    D hn alpha halpha0 halpha1 p hp gamma hgamma fBoundary hfBoundary
    u g hWeak hTrace hg hNoncritical
  let B := Classical.choose hB
  exact ⟨B,exists_original_holder_parameter_branch_of_original_background
    D hn alpha halpha0 halpha1 p hp gamma fBoundary u g hgamma hfBoundary B⟩

theorem exists_smooth_fixed_datum_original_holder_parameter_branch
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (alpha : NNReal) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (p : ℝ) (hp : 1 < p)
    (gamma : E → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma) :
    ∃ (fBoundary w : E → ℝ),
      ContDiff ℝ ∞ fBoundary ∧ HasCompactSupport fBoundary ∧
      IsWeakSolution D.carrier p gamma w (gradient w) ∧
      SameTrace D.carrier p w fBoundary (gradient w) (gradient fBoundary) ∧
      ∃ (B : OriginalHolderNonlinearBackground D (alpha : ℝ) p
          gamma fBoundary w (gradient w))
        (Gamma : OriginalHolder1 D (alpha : ℝ) → E → ℝ) (m0 : ℝ)
        (S : OriginalHolder1 D (alpha : ℝ) → OriginalHolderZero D (alpha : ℝ))
        (W : Set (OriginalHolder1 D (alpha : ℝ))),
        OriginalHolderParameterBranch D (alpha : ℝ) p gamma fBoundary w (gradient w)
          B Gamma m0 S W := by
  have hSeed := Nonlinear.exists_smooth_noncritical_Dirichlet_datum D hn p hp gamma hgamma
  let f := Classical.choose hSeed
  let w := Classical.choose (Classical.choose_spec hSeed)
  let V := Classical.choose (Classical.choose_spec (Classical.choose_spec hSeed))
  have hData := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hSeed))
  have hf : ContDiff ℝ ∞ f := hData.1
  have hfc : HasCompactSupport f := hData.2.1
  have hWeak : IsWeakSolution D.carrier p gamma w (gradient w) := hData.2.2.2.1
  have hTrace : SameTrace D.carrier p w f (gradient w) (gradient f) := hData.2.2.2.2.1
  have hClosure : closure (D.carrier : Set E)⊆(V : Set E) := hData.2.2.2.2.2.2.1
  have hw : ContDiffOn ℝ ∞ w (V : Set E) := hData.2.2.2.2.2.2.2.1
  have hNoncritical : ∀ x∈V,0 < ‖gradient w x‖ := hData.2.2.2.2.2.2.2.2.1
  have hg : ContinuousOn (gradient w) (closure (D.carrier : Set E)) :=
    (NonlinearRegularity.gradient_contDiffOn_infty
      (V : Set E) V.isOpen w hw).continuousOn.mono hClosure
  have hNZ : ∀ x∈closure (D.carrier : Set E),gradient w x≠0 :=
    fun x hx => norm_pos_iff.mp (hNoncritical x (hClosure hx))
  exact ⟨f,w,hf,hfc,hWeak,hTrace,
    exists_original_holder_parameter_branch D hn alpha halpha0 halpha1 p hp
      gamma hgamma f hf w (gradient w) hWeak hTrace hg hNZ⟩

end WeightedCalderon.HolderBanach
end
