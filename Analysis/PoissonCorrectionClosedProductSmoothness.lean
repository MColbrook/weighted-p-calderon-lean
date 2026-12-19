module
public import PhysicalParametricPoissonAllOrders
public import ClosedProductMixedJetBounds
public import SmoothDomainClosureUniqueDiff

/-! The genuine canonical Poisson correction is jointly smooth on the actual
closed spatial domain, with frequency as a true parameter. This follows
from the actual trial-minus-solution equality and the independently constructed
relative closure jets; no global jointly smooth extension is inferred.
Codex AI; standard zero-jet evaluation and exact
product-coordinate pullback are kernel checked. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem poissonCorrection_closed_product_joint_smooth
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    (D : SmoothBoundedDomain (n+1))
    (τ : P × Space (n+1) → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (v : P → Space (n+1) → ℝ)
    (ψ : P → 𝓓((⊤ : TopologicalSpace.Opens (Space (n+1))),ℝ))
    (hψ : ∀ p x,ψ p x=τ (p,x)-v p x)
    (h0 : ContDiffOn ℝ ∞
      (fun z : Space (n+1) × P => iteratedFDeriv ℝ 0 (ψ z.2).toFun z.1)
      (closure (D.carrier : Set (Space (n+1))) ×ˢ (univ : Set P))) :
    ContDiffOn ℝ ∞ (fun q : P × Space (n+1) => v q.1 q.2)
      ((univ : Set P) ×ˢ closure (D.carrier : Set (Space (n+1)))) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Space (n+1)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space (n+1)) ℝ (fun _ => 0)
  have hValue : ContDiffOn ℝ ∞
      (fun z : Space (n+1) × P => ψ z.2 z.1)
      (closure (D.carrier : Set (Space (n+1))) ×ˢ (univ : Set P)) := by
    simpa only [Function.comp_def,L,ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_zero_apply,TestFunction.toFun_eq_coe] using L.contDiff.comp_contDiffOn h0
  have hSwap : ContDiffOn ℝ ∞ (fun q : P × Space (n+1) => ψ q.1 q.2)
      ((univ : Set P) ×ˢ closure (D.carrier : Set (Space (n+1)))) :=
    hValue.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun q hq => ⟨hq.2,mem_univ _⟩)
  apply (hτ.contDiffOn.sub hSwap).congr
  intro q _
  linarith [hψ q.1 q.2]

end WeightedCalderon.GreenSource
