module
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic
/-! The actual finite-subcover step for parameter-IFT neighborhoods.
The selected centers lie in the NONEMPTY original compact class.
The common floor is EXACTLY half an attained minimum of the finitely
many local floors, and is chosen before every covered parameter.
No solution or continuity family is assumed here. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactBackground
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem exists_indexed_open_cover_with_attained_half_minimum
    {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (U : K → Set X) (hU : ∀ x,IsOpen (U x)) (hCenter : ∀ x : K,(x : X)∈U x)
    (m0 : K → ℝ) (hm0 : ∀ x,0 < m0 x) :
    ∃ (N : ℕ) (center : Fin N → K) (c : ℝ),
      1 ≤ N ∧ 0 < c ∧
      (∃ i0 : Fin N,c=m0 (center i0)/2 ∧
        ∀ i : Fin N,m0 (center i0)≤m0 (center i)) ∧
      ∀ x∈K,∃ i : Fin N,x∈U (center i) ∧ c≤m0 (center i)/2 := by
  classical
  have hCover : K⊆⋃ x : K,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hCenter ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hCover
  have hsne : s.Nonempty := by
    obtain ⟨x,hx⟩ := hKne
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨has,_⟩ := mem_iUnion.mp ha
    exact ⟨a,has⟩
  have hMinimum (t : Finset K) (ht : t.Nonempty) :
      ∃ a0∈t,∀ a∈t,m0 a0≤m0 a := by
    induction t using Finset.induction_on with
    | empty => simp at ht
    | @insert a t hat ih =>
      by_cases htne : t.Nonempty
      · obtain ⟨b,hbt,hb⟩ := ih htne
        by_cases hab : m0 a≤m0 b
        · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact hab.trans (hb j hj)
        · refine ⟨b,Finset.mem_insert_of_mem hbt,?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (lt_of_not_ge hab).le
          · exact hb j hj
      · have ht0 := Finset.not_nonempty_iff_eq_empty.mp htne
        subst t
        exact ⟨a,by simp,by simp⟩
  obtain ⟨a0,ha0,hMin⟩ := hMinimum s hsne
  letI : Nonempty s := ⟨⟨a0,ha0⟩⟩
  let N := Fintype.card s
  let e : s ≃ Fin N := Fintype.equivFin s
  let center : Fin N → K := fun i => (e.symm i).val
  let c := m0 a0/2
  refine ⟨N,center,c,Nat.succ_le_iff.mpr Fintype.card_pos,half_pos (hm0 a0),?_,?_⟩
  · refine ⟨e ⟨a0,ha0⟩,?_,?_⟩
    · simp only [center,e.symm_apply_apply,c]
    · intro i
      simpa only [center,e.symm_apply_apply] using hMin (e.symm i).val (e.symm i).property
  · intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨has,hxU⟩ := mem_iUnion.mp ha
    refine ⟨e ⟨a,has⟩,?_,?_⟩
    · simpa only [center,e.symm_apply_apply] using hxU
    · simpa only [center,e.symm_apply_apply,c] using
        div_le_div_of_nonneg_right (hMin a has) (by norm_num : (0 : ℝ)≤2)

end WeightedCalderon.CompactBackground
end
