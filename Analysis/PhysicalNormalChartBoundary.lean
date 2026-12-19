module
public import SourceFirstNormalCoordinates

/-! Actual boundary zero-height follows from the true local physical side
identity and continuity of the inverse chart. No normal boundary value,
trace, ambient gradient or boundary regularity certificate is assumed.
The first topology proof adapts the analytic AI agent's accepted
continuous_inward_function_zero_on_frontier in SmoothDefiningFunctionWindow,
strengthening its global continuity input to actual continuity ON the open
window. New Codex AI; Mathlib topology attribution
and the prior AI foundation's authorship are explicit. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem continuousOn_inward_zero_on_frontier
    {E : Type*} [TopologicalSpace E]
    (Ω O : Set E) (hΩ : IsOpen Ω) (hO : IsOpen O) (r : E → ℝ)
    (hr : ContinuousOn r O) (hside : ∀ x∈O,x∈Ω ↔ 0 < r x) :
    ∀ x∈O∩frontier Ω,r x=0 := by
  intro x hx
  have hnot : x∉Ω := by
    intro hxΩ
    exact hx.2.2 (by simpa only [hΩ.interior_eq] using hxΩ)
  have hnonpos : r x≤0 := by
    by_contra! hpos
    exact hnot ((hside x hx.1).mpr hpos)
  have hnonneg : 0≤r x := by
    by_contra! hneg
    let N := O∩r ⁻¹' Set.Iio 0
    have hN : IsOpen N := hr.isOpen_inter_preimage hO isOpen_Iio
    obtain ⟨y,hyN,hyΩ⟩ := mem_closure_iff.mp hx.2.1 N hN ⟨hx.1,hneg⟩
    exact lt_asymm ((hside y hyN.1).mp hyΩ) hyN.2
  exact le_antisymm hnonpos hnonneg

theorem physical_normal_chart_inverse_zero_on_frontier {n : ℕ}
    (Ω : Set (Space n)) (hΩ : IsOpen Ω)
    (Ψ : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n)
    (hside : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0 < z i) :
    ∀ x∈Ψ.target∩frontier Ω,(Ψ.symm x) i=0 := by
  have hc : Continuous (fun z : Space n => z i) := by fun_prop
  have hr : ContinuousOn (fun x : Space n => (Ψ.symm x) i) Ψ.target :=
    hc.comp_continuousOn Ψ.symm.continuousOn
  apply continuousOn_inward_zero_on_frontier Ω Ψ.target hΩ Ψ.open_target
    (fun x => (Ψ.symm x) i) hr
  intro x hx
  simpa only [Ψ.right_inv hx] using hside (Ψ.symm x) (Ψ.map_target hx)

end WeightedCalderon.GreenSource
