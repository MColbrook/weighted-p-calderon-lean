module
public import ActualZeroPreservingCompactSmoothExtension
public import Mathlib.Analysis.Calculus.MeanValue
/-! A true compact smooth zero-preserving extension has an actual global
Lipschitz/Jacobian bound and agrees with the original first derivative on
the same open neighborhood. No Nemytskii derivative bound is assumed.
OpenAICalderon BSD-3-Clause actual cutoff proof and Mathlib mean-value reuse.
Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_actual_zero_preserving_bounded_derivative_extension
    {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {B : E → F} (hB : ContDiffOn ℝ ∞ B O) (hB0 : B 0 = 0) :
    ∃ (Φ : E → F) (C : NNReal) (V : Set E),
      ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Φ 0 = 0 ∧ LipschitzWith C Φ ∧
      (∀ z,‖fderiv ℝ Φ z‖ ≤ C) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ EqOn Φ B V ∧ EqOn (fderiv ℝ Φ) (fderiv ℝ B) V := by
  obtain ⟨Φ,hΦ,hΦc,hΦ0,V,hV,hKV,hVO,hEq⟩ :=
    exists_actual_compact_smooth_zero_preserving_extension_near_compact hO hK hKO hB hB0
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hΦc
    (show ContDiff ℝ 1 Φ from hΦ.of_le (by simp)) (by norm_num)
  refine ⟨Φ,C,V,hΦ,hΦc,hΦ0,hC,(fun z => norm_fderiv_le_of_lipschitz ℝ hC),
    hV,hKV,hVO,hEq,?_⟩
  intro z hz
  have hGerm : Φ =ᶠ[𝓝 z] B := by
    filter_upwards [hV.mem_nhds hz] with y hy
    exact hEq hy
  exact hGerm.fderiv_eq

end WeightedCalderon.CriticalRegularity
