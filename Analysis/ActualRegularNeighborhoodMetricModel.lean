module
public import CompactSmoothMetricExtension
public import AccessibleRegularWindows

/-! One actual compact smooth SPD model and a genuine weighted regular band.
The band is needed ONLY on Omega intersect the observation room; exterior
values of a remain completely unrestricted. It is derived from the actual
regularNeighborhood definition and compactness, with no ambient field floor.
Codex AI, reusing the attributed compact metric
extension and finite-cover regular-band theorems. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false

theorem exists_actual_regular_neighborhood_compact_metric_model
    {n : ℕ} (Ω : Set (Space n)) (a : Space n → Space n)
    (U : Set (Space n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (K : Set (Space n)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hKR : K ⊆ regularNeighborhood Ω a) :
    ∃ (W : Set (Space n)) (G : CalderonN.MetricField n) (δ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ CalderonN.SmoothMetric univ G ∧
      EqOn G g W ∧ 0 < δ ∧ ∀ x ∈ Ω ∩ W, δ ≤ ‖a x‖ := by
  obtain ⟨V,G,hV,hKV,hVU,hG,hEq⟩ :=
    exists_global_smoothMetric_near_compact U hU g hg K hK hKU
  obtain ⟨δ,hδ,O,hO,hKO,hBand⟩ :=
    exists_uniform_regular_band_neighborhood Ω a K hK hKR
  refine ⟨V ∩ O,G,δ,hV.inter hO,fun x hx => ⟨hKV hx,hKO hx⟩,
    inter_subset_left.trans hVU,hG,hEq.mono inter_subset_left,hδ,?_⟩
  intro x hx
  exact hBand x ⟨hx.1,hx.2.2⟩

end WeightedCalderon.PhysicalExterior
