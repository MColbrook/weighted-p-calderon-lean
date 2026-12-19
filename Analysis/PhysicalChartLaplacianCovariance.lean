module
public import PhysicalFiniteLayerTests
public import Proof.CalderonN.CompactSmoothExtension
public import Proof.CalderonN.MetricPullback
public import Proof.CalderonN.GreenWeak

/-! Actual metric-Laplacian covariance for a smooth LOCAL physical chart.
The derivative is proved invertible from the actual smooth local inverse;
the global smooth germ required by the pinned Piola proof is constructed
from compact extension. No global chart smoothness/invertibility or PDE
covariance certificate is supplied. The first derivative-injectivity proof
adapts the private attributed proof in OpenAICalderon BoundaryNormalMetric
at 606ebcb3305a1780744151f8455e6ab81243e8fc; metric Piola and germ calculus
retain their attribution. New Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Filter Set SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem physical_chart_fderiv_bijective
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    {z : Space n} (hz : z∈Ψ.source) : Function.Bijective (fderiv ℝ Ψ z) := by
  have h := ((hΨi.contDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hz))).differentiableAt (by simp)).hasFDerivAt.comp z
    ((hΨ.contDiffAt (Ψ.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hid : (Ψ.symm : Space n → Space n) ∘ Ψ =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (Ψ.open_source.mem_nhds hz) (fun y hy => Ψ.left_inv hy)
  have hι := (h.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z)
  have hInj : Function.Injective (fderiv ℝ Ψ z) := by
    intro a b hab
    have hh := congrArg (fderiv ℝ Ψ.symm (Ψ z)) hab
    change ((fderiv ℝ Ψ.symm (Ψ z)).comp (fderiv ℝ Ψ z)) a =
      ((fderiv ℝ Ψ.symm (Ψ z)).comp (fderiv ℝ Ψ z)) b at hh
    rwa [hι] at hh
  exact ⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩

theorem physical_laplace_pullback_local_chart
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric Ψ.target g)
    (u : Space n → ℝ) (hu : ContDiffOn ℝ ∞ u Ψ.target)
    {z : Space n} (hz : z∈Ψ.source) :
    CalderonN.laplace (CalderonN.pullbackMetric g Ψ) (u ∘ Ψ) z=
      CalderonN.laplace g u (Ψ z) := by
  obtain ⟨F,hF,_,V,hV,hzV,_,hEq⟩ := CalderonN.exists_contDiff_extension_near_compact
    Ψ.open_source isCompact_singleton (singleton_subset_iff.mpr hz) hΨ
  have hzV' : z∈V := hzV (mem_singleton z)
  have hGerm : F =ᶠ[𝓝 z] Ψ :=
    Filter.mem_of_superset (hV.mem_nhds hzV') (fun x hx => hEq hx)
  have hMetric : EqOn (CalderonN.pullbackMetric g Ψ) (CalderonN.pullbackMetric g F) V := by
    intro x hx
    have hE : F =ᶠ[𝓝 x] Ψ :=
      Filter.mem_of_superset (hV.mem_nhds hx) (fun y hy => hEq hy)
    simp only [CalderonN.pullbackMetric,CalderonN.coordinateJacobian,hE.eq_of_nhds,hE.fderiv_eq]
  have hRead : EqOn (u ∘ Ψ) (u ∘ F) V := fun x hx => congrArg u (hEq hx).symm
  have hD : fderiv ℝ F z=fderiv ℝ Ψ z := hGerm.fderiv_eq
  have hJ : (CalderonN.coordinateJacobian F z).det≠0 :=
    CalderonN.coordinateJacobian_det_ne_zero
      (hD.symm ▸ physical_chart_fderiv_bijective Ψ hΨ hΨi hz)
  calc
    _ = CalderonN.laplace (CalderonN.pullbackMetric g F) (u ∘ F) z :=
      CalderonN.laplace_congrOn hV hMetric hRead hzV'
    _ = CalderonN.laplace g u (F z) :=
      CalderonN.laplace_pullbackMetric Ψ.open_target hg hF hu
        (by rw [hGerm.eq_of_nhds];exact Ψ.map_source hz) hJ
    _ = _ := congrArg (CalderonN.laplace g u) hGerm.eq_of_nhds

end WeightedCalderon.GreenSource
