module

public import KernelSourceJetBounds
public import Proof.CalderonPatch.PointLaplaceOrder
public import Proof.CalderonPatch.SourceJetRange
public import Proof.CalderonN.GreenWeak

/-!
# Local metric Green germs give actual compact-Laplace inverse identities

The potential uses the genuine metric density and the column orientation of the
weak Green law. No compact manifold, global positive-metric inverse or native
inverse-regularity record is assumed. The local law gives the exact inverse on
every actual compact Laplacian test. With genuine smoothness of these potentials,
their proved continuous jet evaluation constructs the actual transposed jet
functional and its exact dual Laplace equation.

Proof reuse: adapted from pinned OpenAICalderon
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause and bundled notices,
Proof/CalderonPatch/KernelJetTransposition.lean,
greenInverseChart_compactLaplace_eqOn and
greenInverseChart_secondJet_compactLaplace.
New Euclidean local-germ interfaces: Codex AI.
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

/-- The literal metric-volume kernel in the column orientation of GreenGerm. -/
def metricVolumeTransposeKernel
    (g : CalderonN.MetricField (m+1)) (G : Y × Y → ℝ) : Y × Y → ℝ :=
  fun z ↦ G (z.2,z.1) * CalderonN.chartVolume g z.2

theorem metric_compact_kernel_integrable
    {U : Set Y} {g : CalderonN.MetricField (m+1)} {G : Y × Y → ℝ}
    (hg : CalderonN.SmoothMetric U g) (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (x : Y) (hx : x ∈ U) :
    IntegrableOn (fun y ↦ metricVolumeTransposeKernel g G (x,y)) (K : Set Y) :=
  ((hG.2.2 x hx).1.integrableOn_compact_subset hKU K.isCompact).mul_continuousOn
    ((CalderonN.contDiffOn_metric_volume hg).continuousOn.mono hKU) K.isCompact

/-- The actual local weak inverse, with its sign and Riemannian density intact. -/
theorem metric_compact_kernel_inverse_laplace
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U)
    (f : 𝓓_{K}(Y, ℝ)) (y : Y) (hy : y ∈ U) :
    compactKernelPotential K (metricVolumeTransposeKernel g G)
      (CalderonPatch.compactLaplace hU hKU hg f) y = -f y := by
  have hs : tsupport (CalderonN.laplace g f) ⊆ (K : Set Y) :=
    (CalderonN.tsupport_laplace_subset g f).trans f.tsupport_subset
  have hzero (x : Y) (hx : x ∉ (K : Set Y)) :
      CalderonN.laplace g f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hs ht))
  have hKeq :
      compactKernelPotential K (metricVolumeTransposeKernel g G)
        (CalderonPatch.compactLaplace hU hKU hg f) y =
      ∫ x, G (x,y) * CalderonN.laplace g f x * CalderonN.chartVolume g x := by
    change (∫ x in (K : Set Y), (G (x,y) * CalderonN.chartVolume g x) *
      CalderonN.laplace g f x) = _
    calc
      _ = ∫ x in (K : Set Y),
          G (x,y) * CalderonN.laplace g f x * CalderonN.chartVolume g x := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by rw [hzero x hx, mul_zero, zero_mul])
  have hUeq :
      (∫ x in U, G (x,y) * (-CalderonN.laplace g f x) *
        CalderonN.chartVolume g x) =
      ∫ x, G (x,y) * (-CalderonN.laplace g f x) * CalderonN.chartVolume g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [hzero x (fun hk ↦ hx (hKU hk)), neg_zero, mul_zero, zero_mul])
  have hneg :
      -compactKernelPotential K (metricVolumeTransposeKernel g G)
        (CalderonPatch.compactLaplace hU hKU hg f) y =
      ∫ x, G (x,y) * (-CalderonN.laplace g f x) * CalderonN.chartVolume g x := by
    rw [hKeq, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hi := (hG.2.2 y hy).2 f f.contDiff f.compact_supp
    (f.tsupport_subset.trans hKU)
  change (∫ x in U, G (x,y) * (-CalderonN.laplace g f x) *
    CalderonN.chartVolume g x) = f y at hi
  rw [hUeq, ← hneg] at hi
  exact neg_eq_iff_eq_neg.mp hi

/-- Transposition of the actual local potential gives the exact dual Laplacian
identity on second jets. Smoothness is explicit here and is discharged by the
actual source construction in applications. -/
theorem metric_compact_kernel_secondJet_compactLaplace
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (h0 : (0 : Y) ∈ U)
    (hSmooth : ∀ f : 𝓓_{K}(Y, ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U)
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
    (f : 𝓓_{K}(Y, ℝ)) :
    -D (CalderonPatch.smoothSecondJet hU h0
      (compactKernelPotential K (metricVolumeTransposeKernel g G)
        (CalderonPatch.compactLaplace hU hKU hg f)) (hSmooth _)) =
      D (CalderonPatch.compactSecondJet f) := by
  have hnear := Filter.mem_of_superset (hU.mem_nhds h0)
    (fun x hx ↦ metric_compact_kernel_inverse_laplace hU hg hG K hKU f x hx)
  have hn : ContDiffOn ℝ ∞ (fun x ↦ -f x) U := f.contDiff.contDiffOn.neg
  rw [CalderonPatch.smoothSecondJet_congr_germ hU hU h0 h0 (hSmooth _) hn hnear]
  let a : CalderonPatch.openChartScalars U := ⟨f, f.contDiff.contDiffOn⟩
  have hjet : CalderonPatch.smoothSecondJet hU h0 (fun x ↦ -f x) hn =
      -CalderonPatch.compactSecondJet f := by
    change CalderonPatch.smoothSecondJet hU h0
      ((-a : CalderonPatch.openChartScalars U) : Y → ℝ)
      (-a : CalderonPatch.openChartScalars U).property =
        -CalderonPatch.compactSecondJet f
    rw [← CalderonPatch.openChartSecondJet_apply hU h0 (-a), map_neg,
      CalderonPatch.openChartSecondJet_apply]
    rfl
  rw [hjet, map_neg, neg_neg]

/-- The transposed functional is genuinely constructed as a continuous linear
map, and its dual test identity follows from the actual local inverse law. -/
theorem exists_metric_compact_kernel_transposed_jet
    {U : Set Y} (hU : IsOpen U)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric U g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm U g G)
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (h0 : (0 : Y) ∈ U)
    (hSmooth : ∀ f : 𝓓_{K}(Y, ℝ), ContDiffOn ℝ ∞
      (compactKernelPotential K (metricVolumeTransposeKernel g G) f) U)
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    ∃ W : 𝓓_{K}(Y, ℝ) →L[ℝ] ℝ,
      (∀ f, W f = -D (CalderonPatch.smoothSecondJet hU h0
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) (hSmooth f))) ∧
      ∀ f, W (CalderonPatch.compactLaplace hU hKU hg f) =
        D (CalderonPatch.compactSecondJet f) := by
  obtain ⟨L,hL⟩ := exists_compact_kernel_second_jet_evaluation
    K (metricVolumeTransposeKernel g G) hU
    (fun x hx ↦ metric_compact_kernel_integrable hg hG K hKU x hx) hSmooth h0
  let C : CalderonPatch.ScalarSecondJet (m+1) →L[ℝ] ℝ :=
    ⟨D, D.continuous_of_finiteDimensional⟩
  refine ⟨-C.comp L, ?_, ?_⟩
  · intro f
    change -D (L f) = _
    rw [hL]
  · intro f
    change -D (L (CalderonPatch.compactLaplace hU hKU hg f)) = _
    rw [hL]
    exact metric_compact_kernel_secondJet_compactLaplace
      hU hg hG K hKU h0 hSmooth D f


end WeightedCalderon.GreenSource
