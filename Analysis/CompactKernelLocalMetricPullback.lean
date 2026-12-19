module

public import CompactKernelSourceCoordinates
public import LocalMetricPullback

/-! Genuine local chart derivatives and a smooth positive pullback metric.
The already reviewed LocalMetricPullback supplies actual local Laplacian
covariance and harmonic pullback; those proofs are reused, not duplicated.
The derivative argument adapts pinned BSD-3-Clause OpenAICalderon
BoundaryNormalMetric. The local matrix-entry proof adapts its MetricPullback.
New assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem fderiv_bijective_of_smooth_local_chart
    {e : OpenPartialHomeomorph Y Y}
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : Y} (hx : x ∈ e.source) : Function.Bijective (fderiv ℝ e x) := by
  have h := ((hes.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt.comp x
      ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hid : (e.symm : Y → Y) ∘ e =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (e.open_source.mem_nhds hx) (fun y hy => e.left_inv hy)
  have hι := (h.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id x)
  have hInj : Function.Injective (fderiv ℝ e x) := by
    intro a b hab
    have hh := congrArg (fderiv ℝ e.symm (e x)) hab
    change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) a =
      ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) b at hh
    rwa [hι] at hh
  exact ⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩

theorem smoothMetric_pullbackMetric_of_contDiffOn
    {U V : Set Y} (hV : IsOpen V)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {F : Y → Y} (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    (hJ : ∀ x ∈ V, (CalderonN.coordinateJacobian F x).det ≠ 0) :
    CalderonN.SmoothMetric V (CalderonN.pullbackMetric g F) := by
  have hJF (i j : Fin (m+1)) :
      ContDiffOn ℝ ∞ (fun x => CalderonN.coordinateJacobian F x i j) V := by
    simp only [CalderonN.coordinateJacobian,CalderonN.coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp
      ((hF.fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply contDiffOn_const)
      (fun _ _ => mem_univ _)
  refine ⟨?_,?_⟩
  · intro i j
    simp only [CalderonN.pullbackMetric,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ =>
      (hJF b i).mul ((hg.1 b a).comp hF hMap)).mul (hJF a j)
  · intro x hx
    unfold CalderonN.pullbackMetric
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hg.2 _ (hMap hx)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hJ x hx))))


end WeightedCalderon.GreenSource
end
