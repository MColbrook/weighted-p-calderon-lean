module
public import SupportedSmoothExtension
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.Algebra.Support
/-! Finite-order supported scalar assembly for ONE genuine ambient extension.
Attributed adaptation of SupportedSmoothExtension by earlier Codex AI
Codex AI, generalized from infinity to the actual finite order.
Mathlib locality, product calculus and actual derivative-support inclusions.
New assembly Codex AI. No extension regularity is assumed as an output. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_order_of_contDiffOn_zero_off_closed
    (d : ℕ∞) (U K : Set E) (hU : IsOpen U) (hK : IsClosed K) (hKU : K⊆U)
    (f : E → F) (hf : ContDiffOn ℝ d f U) (hz : ∀ x∉K,f x=0) :
    ContDiff ℝ d f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxK : x∉K := fun h => hx (hKU h)
    have he : f =ᶠ[nhds x] fun _ => (0 : F) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact hz y hy
    exact (contDiffAt_const : ContDiffAt ℝ d (fun _ : E => (0 : F)) x).congr_of_eventuallyEq he

theorem supported_contDiff_scalar_product
    (d : ℕ∞) (U : Set E) (hU : IsOpen U) (χ f : E → ℝ)
    (hχ : ContDiff ℝ d χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ⊆U) (hf : ContDiffOn ℝ d f U) :
    ContDiff ℝ d (fun x => χ x*f x) ∧
      HasCompactSupport (fun x => χ x*f x) ∧
      tsupport (fun x => χ x*f x)⊆tsupport χ ∧
      tsupport (fderiv ℝ (fun x => χ x*f x))⊆tsupport χ := by
  have hZero : ∀ x∉tsupport χ,χ x*f x=0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hSupport : tsupport (fun x => χ x*f x)⊆tsupport χ :=
    tsupport_mul_subset_left
  exact ⟨contDiff_order_of_contDiffOn_zero_off_closed d U (tsupport χ)
      hU (isClosed_tsupport _) hχU _ (hχ.contDiffOn.mul hf) hZero,
    WeightedCalderon.BoundaryRapid.hasCompactSupport_of_zero_off_compact
      (tsupport χ) hχc _ hZero,
    hSupport,(tsupport_fderiv_subset ℝ).trans hSupport⟩

end WeightedCalderon.CriticalRegularity
