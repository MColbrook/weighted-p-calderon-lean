module
public import CompactSmoothMetricExtension
import Mathlib.Tactic

/-! Genuine compact positive-field rooms and global smooth SPD models.
Both are constructed near ANY compact set, including the empty set.
The tube lemma yields one positive lower bound before all query points;
the attributed compact smooth metric extension yields the actual global model.
No collar containment, connectedness, regularity certificate or chosen
comparison inverse is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric TopologicalSpace WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {m : ℕ}
local notation "X" => EuclideanSpace Real (Fin (m+1))

theorem exists_actual_compact_positive_field_room
    (v : X→X) (hv : Continuous v)
    (U : Set X) (hU : IsOpen U) (hNon : ∀ x∈U,v x≠0)
    (K : Set X) (hK : IsCompact K) (hKU : K⊆U) :
    ∃ (W : Set X) (δ : ℝ),
      IsOpen W ∧ K⊆W ∧ W⊆U ∧ 0<δ ∧ ∀ x∈W,δ≤‖v x‖ := by
  have hPositive : K×ˢ({0} : Set ℝ)⊆{z : X×ℝ | z.2<‖v z.1‖} := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst t
    exact norm_pos_iff.mpr (hNon x (hKU hx))
  obtain ⟨N,J,hN,hJ,hKN,hZero,hNJ⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0:ℝ)))
    (isOpen_lt continuous_snd (hv.norm.comp continuous_fst)) hPositive
  obtain ⟨r,hr,hrJ⟩ := Metric.isOpen_iff.mp hJ 0 (hZero (mem_singleton 0))
  have hHalf : (r/2:ℝ)∈J := by
    apply hrJ
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r/2)]
    linarith
  refine ⟨U∩N,r/2,hU.inter hN,?_,inter_subset_left,by linarith,?_⟩
  · intro x hx
    exact ⟨hKU hx,hKN hx⟩
  · intro x hx
    exact (hNJ (show (x,r/2)∈N×ˢJ from ⟨hx.2,hHalf⟩)).le

theorem exists_actual_compact_positive_metric_model
    (U : Set X) (hU : IsOpen U)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric U g)
    (v : X→X) (hv : Continuous v) (hNon : ∀ x∈U,v x≠0)
    (K : Set X) (hK : IsCompact K) (hKU : K⊆U) :
    ∃ (W : Set X) (G : CalderonN.MetricField (m+1)) (δ : ℝ),
      IsOpen W ∧ K⊆W ∧ W⊆U ∧ CalderonN.SmoothMetric univ G ∧
      EqOn G g W ∧ 0<δ ∧ ∀ x∈W,δ≤‖v x‖ := by
  obtain ⟨N,δ,hN,hKN,hNU,hδ,hBand⟩ :=
    exists_actual_compact_positive_field_room v hv U hU hNon K hK hKU
  obtain ⟨V,G,hV,hKV,hVU,hG,hMatch⟩ :=
    exists_global_smoothMetric_near_compact U hU g hg K hK hKU
  refine ⟨V∩N,G,δ,hV.inter hN,?_,inter_subset_left.trans hVU,hG,?_,hδ,?_⟩
  · intro x hx
    exact ⟨hKV hx,hKN hx⟩
  · intro x hx
    exact hMatch hx.1
  · intro x hx
    exact hBand x hx.2

end WeightedCalderon.CriticalRegularity
