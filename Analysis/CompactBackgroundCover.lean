module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-!
The compactness step at source lines 2672--2675 of Corollary 6.3.
Actual continuous fields on a compact spatial set have a positive
nonvanishing margin stable under a genuine sup-norm perturbation.
A compact coefficient class then admits finitely many fixed test values
and one positive margin. The coefficient-to-solution gradient continuity
needed from the PDE implicit-function argument remains an explicit input;
no Schauder isomorphism, nonlinear stability or inverse uniqueness is
assumed to have been proved by this topological lemma.
New proof assembly: Codex AI. Reuse: pinned Mathlib compact extrema,
continuous-map sup norm and finite subcover, Apache-2.0.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CompactBackground

open Set Filter
open scoped Topology

variable {X Y E B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] [NormedAddCommGroup E]

theorem exists_positive_margin_neighbourhood
    (G : X → C(Y,E)) (x : X) (hG : ContinuousAt G x)
    (hne : ∀ y, G x y ≠ 0) :
    ∃ (m : ℝ) (U : Set X), 0 < m ∧ IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, ∀ y, m ≤ ‖G z y‖ := by
  obtain ⟨y0, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (univ : Set Y).Nonempty) (G x).continuous.norm.continuousOn
  let κ := ‖G x y0‖
  have hκ : 0 < κ := norm_pos_iff.mpr (hne y0)
  have hc : ContinuousAt (fun z => ‖G z - G x‖) x :=
    (hG.sub continuousAt_const).norm
  have hz : ‖G x - G x‖ < κ / 2 := by simpa using half_pos hκ
  have hsmall : {z | ‖G z - G x‖ < κ / 2} ∈ 𝓝 x :=
    hc.eventually (Iio_mem_nhds hz)
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hsmall
  refine ⟨κ / 2, U, half_pos hκ, hUopen, hxU, ?_⟩
  intro z hzU y
  have hperturb : ‖G z y - G x y‖ ≤ ‖G z - G x‖ :=
    (G z - G x).norm_coe_le_norm y
  have htriangle := norm_sub_norm_le (G x y) (G z y)
  rw [norm_sub_rev] at htriangle
  have hbase : κ ≤ ‖G x y‖ := hmin (mem_univ y)
  have hsmallz := hUsub hzU
  change ‖G z - G x‖ < κ / 2 at hsmallz
  linarith

theorem exists_finite_uniform_nonvanishing_tests
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (G : X → B → C(Y,E))
    (hseed : ∀ x ∈ K, ∃ f : B, ContinuousAt (fun z => G z f) x ∧
      ∀ y, G x f y ≠ 0) :
    ∃ (S : Finset B) (c : ℝ), S.Nonempty ∧ 0 < c ∧
      ∀ x ∈ K, ∃ f ∈ S, ∀ y, c ≤ ‖G x f y‖ := by
  classical
  have hlocal (x : K) :
      ∃ (f : B) (m : ℝ) (U : Set X), 0 < m ∧ IsOpen U ∧ x.val ∈ U ∧
        ∀ z ∈ U, ∀ y, m ≤ ‖G z f y‖ := by
    obtain ⟨f, hcont, hne⟩ := hseed x.val x.property
    obtain ⟨m, U, hm, hU, hx, hb⟩ :=
      exists_positive_margin_neighbourhood (fun z => G z f) x.val hcont hne
    exact ⟨f, m, U, hm, hU, hx, hb⟩
  choose f m U hm hU hx hbound using hlocal
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hxK
    exact mem_iUnion.mpr ⟨⟨x,hxK⟩,hx ⟨x,hxK⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  have hsne : s.Nonempty := by
    obtain ⟨x,hxK⟩ := hKne
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hxK)
    obtain ⟨haS,_⟩ := mem_iUnion.mp ha
    exact ⟨a,haS⟩
  have hfloor (t : Finset K) : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ t, c ≤ m a := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a t ha ih =>
        obtain ⟨c,hc,hcm⟩ := ih
        refine ⟨min (m a) c, lt_min (hm a) hc, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hcm j hj)
  obtain ⟨c,hc,hcm⟩ := hfloor s
  refine ⟨s.image f,c,hsne.image f,hc,?_⟩
  intro x hxK
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hxK)
  obtain ⟨haS,hxa⟩ := mem_iUnion.mp ha
  exact ⟨f a,Finset.mem_image.mpr ⟨a,haS,rfl⟩,
    fun y => (hcm a haS).trans (hbound a x hxa y)⟩

theorem exists_indexed_uniform_nonvanishing_tests
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (G : X → B → C(Y,E))
    (hseed : ∀ x ∈ K, ∃ f : B, ContinuousAt (fun z => G z f) x ∧
      ∀ y, G x f y ≠ 0) :
    ∃ (N : ℕ) (f : Fin N → B) (c : ℝ), 1 ≤ N ∧ 0 < c ∧
      ∀ x ∈ K, ∃ r : Fin N, ∀ y, c ≤ ‖G x (f r) y‖ := by
  classical
  obtain ⟨S,c,hSne,hc,hcover⟩ :=
    exists_finite_uniform_nonvanishing_tests K hK hKne G hseed
  obtain ⟨b,hb⟩ := hSne
  letI : Nonempty S := ⟨⟨b,hb⟩⟩
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let f : Fin N → B := fun i => (e.symm i).val
  have hN : 1 ≤ N := Nat.succ_le_iff.mpr Fintype.card_pos
  refine ⟨N,f,c,hN,hc,?_⟩
  intro x hxK
  obtain ⟨b,hb,hbound⟩ := hcover x hxK
  refine ⟨e ⟨b,hb⟩,?_⟩
  simpa only [f,e.symm_apply_apply] using hbound

end WeightedCalderon.CompactBackground
end
