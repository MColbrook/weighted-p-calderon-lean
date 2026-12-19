module

public import MetricGreenCompactInverse

/-!
# Genuine smoothness of metric-density source potentials

A locally smooth scalar multiplier times an actual fixed-support smooth test is
constructed as another test with that SAME support. The local Green-germ symmetry
then identifies the metric-volume column potential with the ordinary row
potential of this actual density-multiplied source, including on the diagonal.
Thus actual ordinary-source smoothness discharges the weighted-potential
smoothness input of the local inverse/jet-transposition theorem.

Reuse: the local-product zero-germ argument is adapted from pinned
OpenAICalderon GreenWeak.lean at 606ebcb3305a1780744151f8455e6ab81243e8fc
(BSD-3-Clause and bundled notices). Actual support, derivatives, products and
Green-germ identities are used; no desired jet bound is an input.
New construction and assembly: Codex AI.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Distributions Topology Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

/-- Multiply the original test by a field smooth only on a neighbourhood of its
actual compact support, preserving that support and proving global smoothness. -/
def fixedSupportLocalProduct
    {U : Set Y} (hU : IsOpen U) (K : Compacts Y) (hKU : (K : Set Y) ⊆ U)
    (w : Y → ℝ) (hw : ContDiffOn ℝ ∞ w U) (f : 𝓓_{K}(Y, ℝ)) :
    𝓓_{K}(Y, ℝ) := by
  have hs : tsupport (f : Y → ℝ) ⊆ U := f.tsupport_subset.trans hKU
  have hc : ContDiff ℝ ∞ (fun x ↦ f x * w x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (f.contDiff.contDiffOn.mul hw).contDiffAt (hU.mem_nhds hx)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hs h))]
        with y hy
      change f y = 0 at hy
      rw [hy, zero_mul]
  refine ⟨fun x ↦ f x * w x,hc,?_⟩
  intro x hx
  change f x * w x = 0
  rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (f.tsupport_subset ht)),
    zero_mul]

theorem fixedSupportLocalProduct_apply
    {U : Set Y} (hU : IsOpen U) (K : Compacts Y) (hKU : (K : Set Y) ⊆ U)
    (w : Y → ℝ) (hw : ContDiffOn ℝ ∞ w U) (f : 𝓓_{K}(Y, ℝ)) (x : Y) :
    fixedSupportLocalProduct hU K hKU w hw f x = f x * w x := rfl

/-- This equality retains the actual density and is valid even when x belongs
to the source support; diagonal symmetry is reflexive equality. -/
theorem metric_compact_kernel_potential_eq_density_source
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (f : 𝓓_{K}(Y, ℝ))
    (x : Y) (hx : x ∈ U) :
    compactKernelPotential K (metricVolumeTransposeKernel g G) f x =
      compactKernelPotential K G
        (fixedSupportLocalProduct hU K hKU (CalderonN.chartVolume g)
          (CalderonN.contDiffOn_metric_volume hg) f) x := by
  apply setIntegral_congr_fun K.isCompact.measurableSet
  intro y hy
  have hs : G (y,x) = G (x,y) := by
    by_cases he : x = y
    · subst y
      rfl
    · exact (hG.2.1 (x,y) ⟨hx,hKU hy,he⟩).symm
  change (G (y,x) * CalderonN.chartVolume g y) * f y =
    G (x,y) * (f y * CalderonN.chartVolume g y)
  rw [hs]
  ring

/-- Every weighted-potential smoothness premise is discharged by actual
ordinary-source smoothness and the explicitly constructed density source. -/
theorem metric_compact_kernel_potential_smooth_of_unweighted
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U)
    (hSmooth : ∀ f : 𝓓_{K}(Y, ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential K G f) U) (f : 𝓓_{K}(Y, ℝ)) :
    ContDiffOn ℝ ∞
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U :=
  (hSmooth (fixedSupportLocalProduct hU K hKU (CalderonN.chartVolume g)
    (CalderonN.contDiffOn_metric_volume hg) f)).congr
      (fun x hx ↦ metric_compact_kernel_potential_eq_density_source
        hU hg hG K hKU f x hx)

/-- Actual ordinary inverse-source smoothness now suffices for constructing the
metric transposed functional and its genuine dual Laplace equation. -/
theorem exists_metric_kernel_transposed_jet_of_unweighted_smooth
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (h0 : (0 : Y) ∈ U)
    (hSmooth : ∀ f : 𝓓_{K}(Y, ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential K G f) U)
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    ∃ W : 𝓓_{K}(Y, ℝ) →L[ℝ] ℝ,
      (∀ f, W f = -D (CalderonPatch.smoothSecondJet hU h0
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f)
        (metric_compact_kernel_potential_smooth_of_unweighted
          hU hg hG K hKU hSmooth f))) ∧
      ∀ f, W (CalderonPatch.compactLaplace hU hKU hg f) =
        D (CalderonPatch.compactSecondJet f) :=
  exists_metric_compact_kernel_transposed_jet hU hg hG K hKU h0
    (metric_compact_kernel_potential_smooth_of_unweighted hU hg hG K hKU hSmooth) D


end WeightedCalderon.GreenSource
