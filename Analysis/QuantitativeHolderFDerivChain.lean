module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Holder

/-! Quantitative actual C1,alpha chain rule with an UNKNOWN outer map
only C1 and true Holder derivative. The operator constant is fixed BEFORE
all maps and budgets; the bound is LINEAR in the outer derivative norm
and Holder cost. This supports genuine bounded C2,alpha chart pullback
with an outer C2,alpha function, without assuming an extra outer derivative.
Codex AI; attributed actual Mathlib chain rule,
Holder/Lipschitz composition and reviewed bounded-bilinear Holder estimate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_holder_fderiv_chain_constant
    {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ K : ℝ≥0,∀ (S : Set X) (f : E → F) (g : X → E),
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ∀ (Cf Cg Mf Mg L a : ℝ≥0),LipschitzWith L g →
      HolderWith Cf a (fderiv ℝ f) →
      HolderOnWith Cg a (fderiv ℝ g) S →
      (∀ y,‖fderiv ℝ f y‖≤(Mf : ℝ)) →
      (∀ x∈S,‖fderiv ℝ g x‖≤(Mg : ℝ)) →
      HolderOnWith (K*(Mf*Cg+Mg*(Cf*L^(a : ℝ)))) a
        (fderiv ℝ (f ∘ g)) S := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (X →L[ℝ] E) := inferInstance
  letI : NormedSpace ℝ (X →L[ℝ] E) := inferInstance
  letI : NormedAddCommGroup (X →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (X →L[ℝ] F) := inferInstance
  let B : (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] E) →L[ℝ] (X →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ X E F
  refine ⟨‖B‖₊,?_⟩
  intro S f g hf hg Cf Cg Mf Mg L a hLip hDF hDG hMf hMg
  have hOuter : HolderOnWith (Cf*L^(a : ℝ)) a
      (fun x => fderiv ℝ f (g x)) S := by
    simpa only [mul_one,Function.comp_def] using
      (hDF.comp hLip.holderWith).holderOnWith S
  have hProduct := holderOnWith_bilinear_of_bounds B S
    (fun x => fderiv ℝ f (g x)) (fderiv ℝ g)
      (Cf*L^(a : ℝ)) Cg Mf Mg a hOuter hDG (fun x _ => hMf (g x)) hMg
  have hChain : fderiv ℝ (f ∘ g)=
      fun x => B (fderiv ℝ f (g x)) (fderiv ℝ g x) := by
    funext x
    have hfD : DifferentiableAt ℝ f (g x) := hf.differentiable (by simp) (g x)
    have hgD : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
    exact (hfD.hasFDerivAt.comp x hgD.hasFDerivAt).fderiv
  rw [←hChain] at hProduct
  exact hProduct

end WeightedCalderon.CriticalRegularity
