module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! The genuine scalar implicit-function theorem in the actual normal variable.
The invertible normal derivative is DERIVED from its nonzero value on 1; no
inverse-map or implicit-solution certificate is assumed. The same differentiability
order, base value, equation germ and uniqueness germ are preserved exactly.
Proof reuse: Winston Yin, Mathlib Analysis/Calculus/ImplicitContDiff.lean (2025,
Apache-2.0), and Mathlib continuous linear open mapping; pinned versions are in
the formalization manifest. This real scalar specialization: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem exists_actual_scalar_implicit_of_nonzero_normal_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℕ∞ω} (f : E × ℝ → ℝ) (z0 : E × ℝ)
    (hf : ContDiffAt ℝ r f z0) (hr : r ≠ 0)
    (hNormal : fderiv ℝ f z0 (0,1) ≠ 0) :
    ∃ ψ : E → ℝ,
      ψ z0.1=z0.2 ∧ ContDiffAt ℝ r ψ z0.1 ∧
      (∀ᶠ x in 𝓝 z0.1,f (x,ψ x)=f z0) ∧
      ∀ᶠ z in 𝓝 z0,f z=f z0 ↔ ψ z.1=z.2 := by
  let L : ℝ →L[ℝ] ℝ := (fderiv ℝ f z0).comp (ContinuousLinearMap.inr ℝ E ℝ)
  have hL1 : L 1 ≠ 0 := hNormal
  have hL : ∀ t : ℝ,L t=t*L 1 := by
    intro t
    simpa only [smul_eq_mul,mul_one] using L.map_smul t (1 : ℝ)
  have hBij : Function.Bijective L := by
    constructor
    · intro x y hxy
      rw [hL x,hL y] at hxy
      exact mul_right_cancel₀ hL1 hxy
    · intro y
      refine ⟨y/(L 1),?_⟩
      rw [hL]
      exact div_mul_cancel₀ y hL1
  have hInv : L.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hBij.1) (LinearMap.range_eq_top.mpr hBij.2),rfl⟩
  let ψ := hf.implicitFunction hr hInv
  exact ⟨ψ,hf.implicitFunction_apply_self hr hInv,
    hf.contDiffAt_implicitFunction hr hInv,
    hf.eventually_apply_implicitFunction hr hInv,
    hf.eventually_apply_eq_iff_implicitFunction hr hInv⟩

end WeightedCalderon.CriticalRegularity
