module
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
/-! The pinned Mathlib Banach open mapping theorem turns actual injectivity
and surjectivity into a continuous linear inverse. Reuses ofBijective
(Sebastien Gouezel, Banach.lean) and the genuine IsInvertible definition
(Invertible.lean); no inverse-bound assumption. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
set_option autoImplicit false
theorem actual_real_banach_map_isInvertible_of_bijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F)
    (hInjective : Function.Injective L) (hSurjective : Function.Surjective L) :
    L.IsInvertible := by
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hInjective)
    (LinearMap.range_eq_top.mpr hSurjective),rfl⟩
end WeightedCalderon.HolderBanach
end
