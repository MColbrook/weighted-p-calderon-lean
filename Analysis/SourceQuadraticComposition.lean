module

public import LocalQuadraticComposition

/-!
# Canonical multiindices in the exact source quadratic composition statement

Local smoothness proves permutation invariance of actual mixed derivatives.
The final statement quantifies over canonical bounded multiindices, as does
the manuscript; bounds for arbitrary derivative words are derived from these.
The canonical index/list bridge is reused from PDEAtlas Team, Apache-2.0.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem vectorCoefficientWord_congr_perm_on_value_open
    {n l r : ℕ} (O : Set (ℝ^l)) (hO : IsOpen O)
    {C : (ℝ^n) × (ℝ^l) → ℝ^r}
    (hC : ContDiffOn ℝ ∞ C {p | p.2 ∈ O})
    {α β : List (Fin n ⊕ Fin l)} (hperm : α.Perm β)
    (p : (ℝ^n) × (ℝ^l)) (hp : p.2 ∈ O) :
    vectorCoefficientWord α C p = vectorCoefficientWord β C p := by
  obtain ⟨χ,V,hχ,_,hχO,hV,hKV,_,hχone,_⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      ({p.2} : Set (ℝ^l)) O isCompact_singleton hO (singleton_subset_iff.mpr hp)
  let D : (ℝ^n) × (ℝ^l) → ℝ^r := fun q => χ q.2 • C q
  have hD : ContDiff ℝ ∞ D := contDiff_value_cutoff O hO χ hχ hχO C hC
  have hnear : D =ᶠ[𝓝 p] C := by
    have hnh : {q : (ℝ^n) × (ℝ^l) | q.2 ∈ V} ∈ 𝓝 p :=
      (hV.preimage continuous_snd).mem_nhds (hKV (mem_singleton _))
    filter_upwards [hnh] with q hq
    change χ q.2 • C q = C q
    rw [hχone hq,one_smul]
  calc
    vectorCoefficientWord α C p = vectorCoefficientWord α D p :=
      (vectorCoefficientWord_eq_of_eventuallyEq hnear α).symm
    _ = vectorCoefficientWord β D p :=
      congrFun (vectorCoefficientWord_congr_perm hD hperm) p
    _ = vectorCoefficientWord β C p := vectorCoefficientWord_eq_of_eventuallyEq hnear β

theorem vectorCoefficientWord_bound_of_canonical_multiindices
    {n l r N : ℕ} (O : Set (ℝ^l)) (hO : IsOpen O)
    {C : (ℝ^n) × (ℝ^l) → ℝ^r}
    (hC : ContDiffOn ℝ ∞ C {p | p.2 ∈ O}) (A : ℝ)
    (hbound : ∀ a : DerivIndex n N, ∀ b : DerivIndex l N,
      a.toList.length+b.toList.length ≤ N →
      ∀ p : (ℝ^n) × (ℝ^l), p.2 ∈ O →
        ‖vectorCoefficientWord (a.toList.map Sum.inl ++ b.toList.map Sum.inr) C p‖ ≤ A) :
    ∀ α : List (Fin n), ∀ β : List (Fin l), α.length+β.length ≤ N →
      ∀ p : (ℝ^n) × (ℝ^l), p.2 ∈ O →
        ‖vectorCoefficientWord (α.map Sum.inl ++ β.map Sum.inr) C p‖ ≤ A := by
  intro α β horder p hp
  have hα : α.length ≤ N := by omega
  have hβ : β.length ≤ N := by omega
  let a := derivIndexOfList α hα
  let b := derivIndexOfList β hβ
  have ha : a.toList.Perm α := derivIndexOfList_toList_perm α hα
  have hb : b.toList.Perm β := derivIndexOfList_toList_perm β hβ
  have hperm :
      (a.toList.map (Sum.inl : Fin n → Fin n ⊕ Fin l) ++ b.toList.map Sum.inr).Perm
      (α.map Sum.inl ++ β.map Sum.inr) := (ha.map _).append (hb.map _)
  rw [← vectorCoefficientWord_congr_perm_on_value_open O hO hC hperm p hp]
  exact hbound a b (by simpa only [ha.length_eq,hb.length_eq] using horder) p hp

set_option maxHeartbeats 1500000 in
theorem source_quadratic_composition_multiindex_estimate
    (n m : ℕ) (hn : 2 ≤ n) (hm : (n : ℝ) < 2*(m : ℝ))
    (δ A : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (C : Fin n → Fin n → (ℝ^n) × (ℝ^n) → ℝ^n)
      (hC : ∀ i j, ContDiffOn ℝ ∞ (C i j)
        {p | p.2 ∈ Metric.ball 0 (2*δ)}),
      (∀ i j, ∀ a b : DerivIndex n (2*m+2),
        a.toList.length+b.toList.length ≤ 2*m+2 →
        ∀ p : (ℝ^n) × (ℝ^n), p.2 ∈ Metric.ball 0 (2*δ) →
          ‖vectorCoefficientWord (a.toList.map Sum.inl ++ b.toList.map Sum.inr) (C i j) p‖ ≤ A) →
      ∀ U V : WholeVectorHs n n m,
        wholeVectorInfinityNorm U+wholeVectorInfinityNorm V ≤ δ →
      ∃ W : WholeVectorHs n n m,
        wholeVectorBase W =ᵐ[volume]
          (fun x => vectorQuadraticReaction C x (wholeVectorBase U x) -
            vectorQuadraticReaction C x (wholeVectorBase V x)) ∧
        ‖W‖ ≤ K*euclideanQuadraticBudget U V := by
  obtain ⟨K,hK,hs⟩ := source_quadratic_composition_estimate n m hn hm δ A hδ hδ1
  refine ⟨K,hK,?_⟩
  intro C hC hbound
  exact hs C hC (fun i j =>
    vectorCoefficientWord_bound_of_canonical_multiindices
      (Metric.ball 0 (2*δ)) Metric.isOpen_ball (hC i j) A (hbound i j))


end

end WeightedCalderon.Nonlinear
