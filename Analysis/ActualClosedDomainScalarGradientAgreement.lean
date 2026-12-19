module
public import ActualClosedTangentScalarReading

/-! Agreement of genuine C1 SCALARS on a true closed domain gives agreement
of their ACTUAL gradients there. Derivative equality holds on the real open
domain and then extends through its actual closure by continuity and the
open physical room. No boundary point evaluation of an Lp class or
prescribed gradient identity is supplied. Codex AI; Mathlib real germ,
Riesz and continuous closure uniqueness proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
    {n : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hEq : EqOn f g (closure Ω∩V)) :
    EqOn (gradient f) (gradient g) (closure Ω∩V) := by
  have hInterior : EqOn (gradient f) (gradient g) (Ω∩V) := by
    intro x hx
    have hGerm : f=ᶠ[𝓝 x]g := by
      filter_upwards [(hΩ.inter hV).mem_nhds hx] with y hy
      exact hEq ⟨subset_closure hy.1,hy.2⟩
    have hD : fderiv ℝ f x=fderiv ℝ g x := hGerm.fderiv_eq
    exact congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm hD
  have hClosed := hInterior.closure
    (actual_gradient_continuous_of_C1 f hf) (actual_gradient_continuous_of_C1 g hg)
  intro x hx
  apply hClosed
  simpa only [inter_comm] using hV.inter_closure ⟨hx.2,hx.1⟩

end WeightedCalderon.CriticalRegularity
