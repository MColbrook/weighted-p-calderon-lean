module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! A higher regularity reading of the ACTUAL gradient promotes the SAME C1
scalar by one order within any set. The derivative is the true Riesz transform
of the actual gradient on a real relative neighborhood, not an arbitrary
gradient extension. This supports the closed-face all-order bootstrap without
inventing ambient finite-order scalar extensions. Mathlib's actual Frechet
successor criterion and Riesz isometry reused with attribution; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem actual_relative_scalar_successor_of_actual_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : Set E) (x0 : E) (hx0 : x0 ∈ S) (k : ℕ)
    (w : E → ℝ) (hw : ContDiff ℝ 1 w) (G : E → E)
    (hG : ContDiffWithinAt ℝ (k : ℕ∞ω) G S x0)
    (hAgree : G =ᶠ[𝓝[S] x0] gradient w) :
    ContDiffWithinAt ℝ ((k : ℕ∞ω)+1) w S x0 := by
  let D := fun x => (InnerProductSpace.toDual ℝ E) (G x)
  have hRiesz : ContDiff ℝ (k : ℕ∞ω) (fun v : E => (InnerProductSpace.toDual ℝ E) v) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.contDiff
  have hD : ContDiffWithinAt ℝ (k : ℕ∞ω) D S x0 :=
    hRiesz.contDiffAt.comp_contDiffWithinAt x0 hG
  let U := S∩{x | G x=gradient w x}
  have hU : U ∈ 𝓝[insert x0 S] x0 := by
    rw [insert_eq_of_mem hx0]
    exact inter_mem self_mem_nhdsWithin hAgree
  apply (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := (k : ℕ∞ω)) (by simp)).mpr
  refine ⟨U,hU,(fun x hx => mem_insert_of_mem _ hx.1),(by simp),D,?_,hD⟩
  intro x hx
  have hDx : D x=fderiv ℝ w x := by
    dsimp only [D]
    rw [hx.2]
    exact (InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ w x)
  rw [hDx]
  exact (hw.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt

end WeightedCalderon.CriticalRegularity
