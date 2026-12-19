module
public import ActualNormalStripImages
import Mathlib.Tactic

/-! An actual bounded open enlargement built from the half-width physical
normal strip. The entire original closure is included and the added exterior
is exactly the true negative-time half-strip. The compact smaller strip
remains inside the original open collar. These are geometric conclusions,
not supplied domain or exterior-form certificates.
New Codex AI; existing collar topology is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem normal_strip_enlargement_properties
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ) (hδ : 0<δ)
    (hV : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (Ω U : Set Y) (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hZero : range (fun q : Q => E (q,0)) = frontier Ω)
    (hSide : ∀ q∈((univ : Set Q) ×ˢ Ioo (-δ) δ),(E q∈Ω ↔ 0<q.2))
    (hVU : E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ) ⊆ U) :
    let A := Ω ∪ E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) (δ/2))
    let K := E '' ((univ : Set Q) ×ˢ Icc (-δ/2) (δ/2))
    IsOpen A ∧ Bornology.IsBounded A ∧ closure Ω⊆A ∧ A⊆Ω∪U ∧
      IsCompact K ∧ K⊆U ∧
      A \ closure Ω = E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0) ∧
      Disjoint (E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)) (closure Ω) := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  let J : Set (Q × ℝ) := univ ×ˢ Ioo (-δ/2) (δ/2)
  let C : Set (Q × ℝ) := univ ×ˢ Icc (-δ/2) (δ/2)
  have hJC : J⊆C := by
    intro q hq
    exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩
  have hCV : C⊆V := by
    intro q hq
    refine ⟨mem_univ _,?_,?_⟩ <;> linarith [hq.2.1,hq.2.2]
  have hJV : Ioo (-δ/2) (δ/2) ⊆ Ioo (-δ) δ := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hOpen : IsOpen (Ω∪E '' J) :=
    hΩ.union (normal_time_image_isOpen E δ hV H hH (-δ/2) (δ/2) hJV)
  have hCompact : IsCompact (E '' C) :=
    normal_closed_time_image_isCompact E δ H hH (-δ/2) (δ/2)
      (by linarith) (by linarith)
  have hClosure : closure Ω⊆Ω∪E '' J := by
    intro x hx
    by_cases hi : x∈Ω
    · exact Or.inl hi
    · have hf : x∈frontier Ω := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hx,subset_closure hi⟩
      rw [←hZero] at hf
      obtain ⟨q,rfl⟩ := hf
      exact Or.inr ⟨(q,0),⟨mem_univ _,by constructor <;> linarith⟩,rfl⟩
  have hContain : E '' C⊆U := image_mono hCV |>.trans hVU
  have hNeg : Disjoint (E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)) (closure Ω) :=
    normal_negative_time_image_disjoint_closure E δ hδ hV H hH Ω hSide
      (-δ/2) (by linarith)
  refine ⟨hOpen,hbΩ.union (hCompact.isBounded.subset (image_mono hJC)),
    hClosure,?_,hCompact,hContain,?_,hNeg⟩
  · intro x hx
    rcases hx with hx|hx
    · exact Or.inl hx
    · exact Or.inr (hContain (image_mono hJC hx))
  · ext x
    constructor
    · rintro ⟨hx,hxCl⟩
      rcases hx with hx|⟨⟨q,t⟩,hqt,rfl⟩
      · exact False.elim (hxCl (subset_closure hx))
      · have hnotpos : ¬0<t := by
          intro ht
          exact hxCl (subset_closure ((hSide (q,t) (hCV (hJC hqt))).mpr ht))
        have hne : t≠0 := by
          intro ht
          subst t
          have hz : E (q,0)∈frontier Ω := by
            rw [←hZero]
            exact mem_range_self q
          exact hxCl (frontier_subset_closure hz)
        have htneg : t<0 := by
          rcases lt_or_eq_of_le (le_of_not_gt hnotpos) with ht|ht
          · exact ht
          · exact False.elim (hne ht)
        exact ⟨(q,t),⟨mem_univ _,hqt.2.1,htneg⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      refine ⟨Or.inr ⟨q,⟨mem_univ _,hq.2.1,?_⟩,rfl⟩,?_⟩
      · linarith [hq.2.2]
      · exact fun hx => disjoint_left.mp hNeg ⟨q,hq,rfl⟩ hx

end WeightedCalderon.GreenSource
