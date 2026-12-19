module
public import CompactPositiveMetricNeighborhood
import Mathlib.Tactic
/-! Actual compact product tube inside an arbitrary open patch.
Mathlib's generalized tube lemma (Apache-2.0); assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Metric
set_option autoImplicit false
theorem exists_uniform_closed_tube_in_open
    {P : Type*} [TopologicalSpace P] (K : Set P) (hK : IsCompact K)
    (V : Set (P × ℝ)) (hV : IsOpen V)
    (hKV : K ×ˢ ({0} : Set ℝ) ⊆ V) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧
      ∃ r > 0,W ×ˢ closedBall (0 : ℝ) r ⊆ V := by
  obtain ⟨W,U,hW,hU,hKW,hZero,hWU⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0 : ℝ))) hV hKV
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU 0 (hZero (mem_singleton 0))
  refine ⟨W,hW,hKW,r/2,by positivity,?_⟩
  rintro ⟨p,t⟩ ⟨hp,ht⟩
  apply hWU
  refine ⟨hp,hrU ?_⟩
  change dist t 0 < r
  change dist t 0 ≤ r/2 at ht
  linarith
end WeightedCalderon.InterfaceGluing
