module

public import SmoothClosureW1p
public import SourceExtension
public import WeakDirichletExistence

/-!
# A genuine ambient smooth boundary datum for a solution smooth near the closure

A smooth compact cutoff gives an actual globally smooth compact extension
agreeing with the solution and its canonical gradient on the full closed
domain. The resulting same-trace assertion is proved in the actual W0^{1,p}
approximation model, using zero almost-everywhere differences.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions InnerProductSpace Topology

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_smooth_compact_boundary_extension (D : SmoothBoundedDomain n)
    (W : TopologicalSpace.Opens (Space n))
    (hΩW : closure (D.carrier : Set (Space n)) ⊆ (W : Set (Space n)))
    (u : Space n → ℝ) (hu : ContDiffOn ℝ ∞ u (W : Set (Space n))) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x ∈ closure (D.carrier : Set (Space n)), f x = u x) ∧
      (∀ x ∈ closure (D.carrier : Set (Space n)), gradient f x = gradient u x) := by
  obtain ⟨χ, V, hχ, hχc, hχW, hV, hΩV, hVW, hχone, hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact (closure (D.carrier : Set (Space n)))
      (W : Set (Space n)) D.bounded.isCompact_closure W.isOpen hΩW
  let f : Space n → ℝ := fun x => χ x * u x
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · exact hχ.contDiffAt.mul (hu.contDiffAt (W.isOpen.mem_nhds hx))
    · have hnot : x ∉ tsupport χ := fun ht => hx (hχW ht)
      have hz : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds hnot] with y hy
        have hc : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [f, hc, zero_mul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Space n => (0 : ℝ)) x)
        |>.congr_of_eventuallyEq hz
  have heq : ∀ x ∈ V, f x = u x := by
    intro x hx
    simp only [f, hχone hx, one_mul]
  refine ⟨f, hf, hχc.mul_right, (fun x hx => heq x (hΩV hx)), ?_⟩
  intro x hx
  have hlocal : f =ᶠ[𝓝 x] u := by
    filter_upwards [hV.mem_nhds (hΩV hx)] with y hy
    exact heq y hy
  exact congrArg (fun L : Space n →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ (Space n)).symm L)
    (hlocal.fderiv_eq (𝕜 := ℝ))

set_option maxHeartbeats 1500000 in
theorem sameTrace_of_eqOn_closure_with_gradient (D : SmoothBoundedDomain n) (p : ℝ)
    (u f : Space n → ℝ)
    (hvalue : ∀ x ∈ closure (D.carrier : Set (Space n)), f x = u x)
    (hgradient : ∀ x ∈ closure (D.carrier : Set (Space n)), gradient f x = gradient u x) :
    SameTrace D.carrier p u f (gradient u) (gradient f) := by
  have hv : (fun _ : Space n => (0 : ℝ)) =ᵐ[domainMeasure D.carrier] (fun x => u x - f x) := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    rw [hvalue x (subset_closure hx), sub_self]
  have hg : (fun _ : Space n => (0 : Space n)) =ᵐ[domainMeasure D.carrier]
      (fun x => gradient u x - gradient f x) := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    rw [hgradient x (subset_closure hx), sub_self]
  exact hasZeroTrace_congr_ae hv hg (hasZeroTrace_zero D.carrier p)


end WeightedCalderon.Nonlinear
