module
public import ParametricPhysicalMetricTrial
public import PhysicalLayerWavePhase

/-! Entire PHYSICAL frontier invariance of the actual finite layer datum.
Changing truncation order does not change any boundary value. Scaling a genuine
frequency has the exact corresponding plane-wave datum whenever the literal
amplitudes agree. Both statements include frontier points outside the chart.
Codex AI; actual normal-face geometry and the attributed
finite-profile face theorem are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem physicalParametricLayerTrial_frontier_order_independent
    (Ω : Set (X (n+1))) (hΩ : IsOpen Ω)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    {U : Set (P × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : P × X n → ℂ) (η : ContDiffBump (0 : ℝ))
    (phase : P × X n → ℝ) (M M' : ℕ) (h : ℝ) (p : P) :
    EqOn (fun x => physicalParametricLayerTrial B Ψ a η phase M h (p,x))
      (fun x => physicalParametricLayerTrial B Ψ a η phase M' h (p,x))
      (frontier Ω) := by
  intro x hx
  dsimp only
  by_cases hxT : x∈Ψ.target
  · obtain ⟨y,hy,hyx⟩ := physical_normal_chart_frontier_is_face Ω hΩ Ψ hSide x ⟨hxT,hx⟩
    rw [←hyx,physicalParametricLayerTrial_on_face B Ψ a η
      (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)),
      physicalParametricLayerTrial_on_face B Ψ a η
      (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le))]
    exact hy
    exact hy
  · simp [physicalParametricLayerTrial,physicalChartZeroExtension,hxT]

theorem physicalParametricLayerTrial_frontier_frequency_scaling
    (Ω : Set (X (n+1))) (hΩ : IsOpen Ω)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    {U : Set (X n × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (a : X n × X n → ℂ) (η : ContDiffBump (0 : ℝ))
    (M M' : ℕ) (h : ℝ) (ν : X n)
    (hAmp : ∀ y,a (ν,y)=a (h⁻¹ • ν,y)) :
    EqOn (fun x => physicalParametricLayerTrial B Ψ a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M h (ν,x))
      (fun x => physicalParametricLayerTrial B Ψ a η
        (ParametricLayerCoefficients.planePhase (fun ξ : X n => ξ)) M' 1 (h⁻¹ • ν,x))
      (frontier Ω) := by
  intro x hx
  dsimp only
  by_cases hxT : x∈Ψ.target
  · obtain ⟨y,hy,hyx⟩ := physical_normal_chart_frontier_is_face Ω hΩ Ψ hSide x ⟨hxT,hx⟩
    rw [←hyx,physicalParametricLayerTrial_on_face B Ψ a η
      (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)),
      physicalParametricLayerTrial_on_face B Ψ a η
      (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le))]
    · rw [hAmp y]
      congr 3
      simp only [ParametricLayerCoefficients.planePhase,PiLp.smul_apply,smul_eq_mul,
        div_one,div_eq_mul_inv,inv_one,mul_one,Finset.mul_sum]
      apply congrArg (fun r : ℝ => (r : ℂ))
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    · exact hy
    · exact hy
  · simp [physicalParametricLayerTrial,physicalChartZeroExtension,hxT]

end WeightedCalderon.GreenSource
