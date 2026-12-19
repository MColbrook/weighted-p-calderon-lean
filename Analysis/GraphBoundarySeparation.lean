module

public import ContinuousGraphFluxLimit
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! True ambient compact smooth tests separate a continuous scalar on a
physical graph. The proof constructs a nonnegative compact bump at any
putative positive point, and uses the actual closed graph embedding and
Lebesgue full support to make its integral strictly positive. Applied to
the boundary-layer identity, this yields pointwise zero conormal pairing.
No boundary support, normal-trace or pointwise separation field is assumed.
Author: Codex AI. Mathlib bump/integral positivity
and the attributed PDEAtlas closed graph embedding are reused. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open SobolevSpace.Boundary.Flux.Graph
open scoped ContDiff Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem continuous_graph_nonpos_of_all_ambient_tests
    {m : ℕ} (R : TopologicalSpace.Opens (Space (m+1)))
    (A : Space (m+1) ≃L[ℝ] Space (m+1)) (g : Space m → ℝ) (hg : Continuous g)
    (H : Space (m+1) → ℝ) (hH : Continuous H)
    (htest : ∀ η : SmoothTest R,
      (∫ y, η (linearGraphParametrization A g y) * H (linearGraphParametrization A g y)) = 0)
    (y : Space m) (hy : linearGraphParametrization A g y ∈ R) :
    H (linearGraphParametrization A g y) ≤ 0 := by
  by_contra hn
  have hpos : 0 < H (linearGraphParametrization A g y) := lt_of_not_ge hn
  let O : Set (Space (m+1)) := (R : Set (Space (m+1))) ∩ {x | 0 < H x}
  have hO : IsOpen O := R.isOpen.inter (isOpen_lt continuous_const hH)
  obtain ⟨χ,hχO,hχc,hχ,hχrange,hχy⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hO.mem_nhds ⟨hy,hpos⟩)
  let η : SmoothTest R := ⟨χ,hχ,hχc,hχO.trans inter_subset_left⟩
  let f : Space m → ℝ := fun z ↦ χ (linearGraphParametrization A g z) * H (linearGraphParametrization A g z)
  have hp := (isClosedEmbedding_linearGraphParametrization A g hg)
  have hfc : HasCompactSupport f := (show HasCompactSupport (fun x ↦ χ x * H x) from hχc.mul_right).comp_isClosedEmbedding hp
  have hfp : Continuous f := (hχ.continuous.mul hH).comp hp.continuous
  have hfn : 0 ≤ f := by
    intro z
    change 0 ≤ χ (linearGraphParametrization A g z) * H (linearGraphParametrization A g z)
    by_cases hz : linearGraphParametrization A g z ∈ tsupport χ
    · exact mul_nonneg (hχrange (mem_range_self _)).1 ((hχO hz).2.le)
    · simp only [image_eq_zero_of_notMem_tsupport hz,zero_mul,le_refl]
  have hfy : f y ≠ 0 := by
    dsimp only [f]
    rw [hχy,one_mul]
    exact hpos.ne'
  have hi : 0 < ∫ z, f z := hfp.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hfn hfy
  have hz : (∫ z, f z) = 0 := htest η
  exact (ne_of_gt hi) hz

 theorem continuous_graph_eq_zero_of_all_ambient_tests
    {m : ℕ} (R : TopologicalSpace.Opens (Space (m+1)))
    (A : Space (m+1) ≃L[ℝ] Space (m+1)) (g : Space m → ℝ) (hg : Continuous g)
    (H : Space (m+1) → ℝ) (hH : Continuous H)
    (htest : ∀ η : SmoothTest R,
      (∫ y, η (linearGraphParametrization A g y) * H (linearGraphParametrization A g y)) = 0)
    (y : Space m) (hy : linearGraphParametrization A g y ∈ R) :
    H (linearGraphParametrization A g y) = 0 := by
  have hle := continuous_graph_nonpos_of_all_ambient_tests R A g hg H hH htest y hy
  have hge := continuous_graph_nonpos_of_all_ambient_tests R A g hg (fun x ↦ -H x) hH.neg
    (fun η ↦ by simpa only [mul_neg,integral_neg,htest η,neg_zero]) y hy
  exact le_antisymm hle (neg_nonpos.mp hge)

 theorem graph_conormal_eq_zero_of_continuous_weak_flux
    {m : ℕ} (Ω R : TopologicalSpace.Opens (Space (m+1)))
    (A : Space (m+1) ≃L[ℝ] Space (m+1)) (g : Space m → ℝ)
    (hg : ContDiff ℝ ∞ g) (F : Space (m+1) → Space (m+1)) (hF : Continuous F)
    (hside : ∀ x ∈ R, x ∈ Ω ↔ x ∈ linearEpigraph A g)
    (hweak : ∀ φ : SmoothTest R,
      (∫ x, fderiv ℝ (φ : Space (m+1) → ℝ) x (F x) ∂domainMeasure Ω) = 0)
    (x : Space (m+1)) (hx : x ∈ R) (hheight : linearGraphHeight A g x = 0) :
    fderiv ℝ (linearGraphHeight A g) x (F x) = 0 := by
  have hgraph : x ∈ Set.range (linearGraphParametrization A g) := by
    rw [range_linearGraphParametrization A g hg.continuous]
    exact (mem_frontier_linearEpigraph_iff A g hg.continuous x).mpr hheight
  obtain ⟨y,rfl⟩ := hgraph
  apply continuous_graph_eq_zero_of_all_ambient_tests R A g hg.continuous
    (fun z ↦ fderiv ℝ (linearGraphHeight A g) z (F z))
    (((linearGraphHeight_contDiff A hg).continuous_fderiv (by simp)).clm_apply hF)
    (fun η ↦ integral_graph_conormal_eq_zero_of_continuous_weak_flux Ω R A g hg F hF hside hweak η) y hx

end WeightedCalderon.WeakProblem
