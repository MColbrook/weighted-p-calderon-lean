module

public import PairedSmoothCharts
public import CompactKernelLocalMetricPullback

/-! Actual metric transport by the transition between two genuine smooth source
charts. Equality of their actual pulled-back metric fields is converted into
a physical metric isometry, using actual first chain rules and the inverse
identities of the charts. No transition-isometry certificate is supplied.
Reuse: pinned BSD-3-Clause OpenAICalderon coordinate matrices/pullback metric;
Mathlib Frechet chain rules; the previously checked actual smooth charts.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set
open scoped ContDiff Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem coordinateJacobian_comp_point
    {F G : Y → Y} {x : Y}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G (F x)) :
    CalderonN.coordinateJacobian (G ∘ F) x =
      CalderonN.coordinateJacobian G (F x) * CalderonN.coordinateJacobian F x := by
  change CalderonN.coordinateMatrix (fderiv ℝ (G ∘ F) x) =
    CalderonN.coordinateMatrix (fderiv ℝ G (F x)) *
      CalderonN.coordinateMatrix (fderiv ℝ F x)
  rw [(hG.hasFDerivAt.comp x hF.hasFDerivAt).fderiv,
    CalderonN.coordinateMatrix_comp]

theorem pullbackMetric_comp_point
    (g : CalderonN.MetricField (m+1)) {F G : Y → Y} {x : Y}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G (F x)) :
    CalderonN.pullbackMetric g (G ∘ F) x =
      CalderonN.pullbackMetric (CalderonN.pullbackMetric g G) F x := by
  simp only [CalderonN.pullbackMetric,coordinateJacobian_comp_point hF hG,
    Function.comp_apply,Matrix.transpose_mul,Matrix.mul_assoc]

theorem pullbackMetric_congr_germ
    (g : CalderonN.MetricField (m+1)) {F H : Y → Y} {x : Y}
    (h : F =ᶠ[𝓝 x] H) :
    CalderonN.pullbackMetric g F x = CalderonN.pullbackMetric g H x := by
  have h0 : F x = H x := h.eq_of_nhds
  have h1 : fderiv ℝ F x = fderiv ℝ H x := h.fderiv_eq
  simp only [CalderonN.pullbackMetric,CalderonN.coordinateJacobian,h0,h1]

theorem pullbackMetric_id_point (g : CalderonN.MetricField (m+1)) (x : Y) :
    CalderonN.pullbackMetric g id x = g x := by
  simp [CalderonN.pullbackMetric,CalderonN.coordinateJacobian,
    CalderonN.coordinateMatrix_id]

theorem source_chart_transition_metric_of_pullback_eq
    (e₁ e₂ : OpenPartialHomeomorph Y Y)
    (he₁ : ContDiffOn ℝ ∞ e₁ e₁.source)
    (hes₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hes₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target)
    (g₁ g₂ : CalderonN.MetricField (m+1))
    {V : Set Y} (hV₁ : V ⊆ e₁.target) (hV₂ : V ⊆ e₂.target)
    (hEq : EqOn (CalderonN.pullbackMetric g₁ e₁.symm)
      (CalderonN.pullbackMetric g₂ e₂.symm) V)
    {x : Y} (hx : x ∈ e₁.source) (hxe : e₁ x ∈ V) :
    g₁ x = CalderonN.pullbackMetric g₂ (e₂.symm ∘ e₁) x := by
  have hd := (he₁.differentiableOn (by simp)).differentiableAt
    (e₁.open_source.mem_nhds hx)
  have hdi₁ := (hes₁.differentiableOn (by simp)).differentiableAt
    (e₁.open_target.mem_nhds (hV₁ hxe))
  have hdi₂ := (hes₂.differentiableOn (by simp)).differentiableAt
    (e₂.open_target.mem_nhds (hV₂ hxe))
  have hInv : e₁.symm ∘ e₁ =ᶠ[𝓝 x] id := by
    filter_upwards [e₁.open_source.mem_nhds hx] with y hy
    exact e₁.left_inv hy
  have hCancel :
      CalderonN.pullbackMetric (CalderonN.pullbackMetric g₁ e₁.symm) e₁ x = g₁ x :=
    (pullbackMetric_comp_point g₁ hd hdi₁).symm.trans
      ((pullbackMetric_congr_germ g₁ hInv).trans (pullbackMetric_id_point g₁ x))
  calc
    g₁ x =
        CalderonN.pullbackMetric (CalderonN.pullbackMetric g₁ e₁.symm) e₁ x :=
      hCancel.symm
    _ = CalderonN.pullbackMetric (CalderonN.pullbackMetric g₂ e₂.symm) e₁ x := by
      exact congrArg
        (fun M : CalderonN.Mat (m+1) =>
          (CalderonN.coordinateJacobian e₁ x)ᵀ * M *
            CalderonN.coordinateJacobian e₁ x) (hEq hxe)
    _ = CalderonN.pullbackMetric g₂ (e₂.symm ∘ e₁) x :=
      (pullbackMetric_comp_point g₂ hd hdi₂).symm

end WeightedCalderon.GreenSource
end
