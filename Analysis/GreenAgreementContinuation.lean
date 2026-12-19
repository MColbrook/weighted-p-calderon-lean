module

public import EuclideanPuncturedContinuation
public import OrdinaryKernelSecondJetRangeAtPoint
public import Proof.CalderonN.GreenWeak

/-! Genuine Green and ordinary-source agreement extends through a connected
matching-metric region from one connected nonempty open matching region.
Two actual scalar unique-continuation applications run on punctured domains.
They use the SAME continued metric; no continuation between different operators
is asserted. Actual GreenGerm weak laws supply off-pole harmonicity. Ordinary
source integrals then agree because the single diagonal point has zero genuine
Lebesgue measure. No boundary or DN initialization is supplied here.
Reuse: attributed pinned Carleman scalar UCP, genuine punctured topology,
GreenWeak harmonic-column proofs and Mathlib no-atoms integral congruence.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem harmonic_of_metric_eqOn
    {U : Set Y} (hU : IsOpen U)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hMetric : EqOn g₁ g₂ U)
    {u : Y → ℝ} (hu : CalderonN.Harmonic U g₂ u) :
    CalderonN.Harmonic U g₁ u := by
  refine ⟨hu.1,fun x hx => ?_⟩
  exact (CalderonN.laplace_congrOn hU hMetric (fun _ _ => rfl) hx).trans
    (hu.2 x hx)

theorem greenGerm_eqOn_offDiagonal_of_open_matching
    (hn : 2 ≤ m+1) {U O : Set Y}
    (hU : IsOpen U) (hConn : IsConnected U)
    (hO : IsOpen O) (hOConn : IsConnected O) (hOU : O ⊆ U)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hg₁ : CalderonN.SmoothMetric U g₁)
    (hg₂ : CalderonN.SmoothMetric U g₂)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm U g₁ G₁)
    (hG₂ : CalderonN.GreenGerm U g₂ G₂)
    (hMetric : EqOn g₁ g₂ U)
    (hKnown : EqOn G₁ G₂ (CalderonN.OffDiagonal O)) :
    EqOn G₁ G₂ (CalderonN.OffDiagonal U) := by
  have hgp (P : Y) : CalderonN.SmoothMetric (U \ {P}) g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono sdiff_subset,fun x hx => hg₁.2 x hx.1⟩
  have hCols (y : Y) (hy : y ∈ O) :
      EqOn (fun x => G₁ (x,y)) (fun x => G₂ (x,y)) (U \ {y}) := by
    have hH₁ := hG₁.harmonic_left hU hg₁ (hOU hy)
    have hH₂ := harmonic_of_metric_eqOn (hU.sdiff isClosed_singleton)
      (hMetric.mono sdiff_subset) (hG₂.harmonic_left hU hg₂ (hOU hy))
    apply CalderonN.harmonic_eqOn_of_eqOn_open
      (hU.sdiff isClosed_singleton)
      (isConnected_open_punctured_euclidean hn hU hConn y)
      (hO.sdiff isClosed_singleton)
      (isConnected_open_punctured_euclidean hn hO hOConn y).1
      (fun x hx => ⟨hOU hx.1,hx.2⟩) (hgp y) hH₁ hH₂
    intro x hx
    exact hKnown ⟨hx.1,hy,fun h => hx.2 (mem_singleton_iff.mpr h)⟩
  have hRows (x : Y) (hx : x ∈ U) :
      EqOn (fun y => G₁ (x,y)) (fun y => G₂ (x,y)) (U \ {x}) := by
    have hH₁ := hG₁.harmonic_right hU hg₁ hx
    have hH₂ := harmonic_of_metric_eqOn (hU.sdiff isClosed_singleton)
      (hMetric.mono sdiff_subset) (hG₂.harmonic_right hU hg₂ hx)
    apply CalderonN.harmonic_eqOn_of_eqOn_open
      (hU.sdiff isClosed_singleton)
      (isConnected_open_punctured_euclidean hn hU hConn x)
      (hO.sdiff isClosed_singleton)
      (isConnected_open_punctured_euclidean hn hO hOConn x).1
      (fun y hy => ⟨hOU hy.1,hy.2⟩) (hgp x) hH₁ hH₂
    intro y hy
    exact hCols y hy.1
      ⟨hx,fun h => hy.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp h).symm)⟩
  intro z hz
  exact hRows z.1 hz.1
    ⟨hz.2.1,fun h => hz.2.2 (mem_singleton_iff.mp h).symm⟩

theorem compact_kernel_potential_eqOn_of_green_eqOn
    {U : Set Y} {G₁ G₂ : Y × Y → ℝ}
    (hG : EqOn G₁ G₂ (CalderonN.OffDiagonal U))
    (K : Compacts Y) (hKU : (K : Set Y) ⊆ U) (f : 𝓓_{K}(Y,ℝ)) :
    EqOn (compactKernelPotential K G₁ f) (compactKernelPotential K G₂ f) U := by
  intro x hx
  change (∫ y in (K : Set Y), G₁ (x,y)*f y) =
    (∫ y in (K : Set Y), G₂ (x,y)*f y)
  apply integral_congr_ae
  have hneq : ∀ᵐ y ∂(volume : Measure Y), y ≠ x := by
    apply ae_iff.mpr
    simpa using (measure_singleton x : (volume : Measure Y) {x} = 0)
  filter_upwards [ae_restrict_mem K.isCompact.measurableSet,
    hneq.filter_mono (ae_mono Measure.restrict_le_self)] with y hy hne
  rw [hG ⟨hx,hKU hy,hne.symm⟩]

end WeightedCalderon.GreenSource
end
