module
public import ActualNormalStripImages
public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-! Closure and BOTH boundary faces of an actual compact normal interval.
The actual endpoint homeomorphism and compactness derive the full closed image;
the frontier of its open time interval is exactly the two endpoint faces.
This supplies true inner/outer exterior geometry without a caller boundary
certificate. Codex AI; accepted collar topology and
pinned Mathlib interval closure and continuous-image proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem normal_time_interval_closure
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ)
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (a b : ℝ) (hab : a<b) (ha : -δ<a) (hb : b<δ) :
    closure (E '' ((univ : Set Q) ×ˢ Ioo a b)) =
      E '' ((univ : Set Q) ×ˢ Icc a b) := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hC : IsCompact (E '' ((univ : Set Q) ×ˢ Icc a b)) :=
    normal_closed_time_image_isCompact E δ H hH a b ha hb
  have hSub : ((univ : Set Q) ×ˢ Ioo a b) ⊆ ((univ : Set Q) ×ˢ Icc a b) := by
    intro q hq
    exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩
  apply subset_antisymm (closure_minimal (image_mono hSub) hC.isClosed)
  rintro y ⟨⟨q,t⟩,hqt,rfl⟩
  have hf : Continuous (fun q : V => E (q : Q × ℝ)) := by
    have hEq : (fun q : V => E (q : Q × ℝ)) = fun q : V => (H q : Y) :=
      funext fun q => (hH q).symm
    rw [hEq]
    exact continuous_subtype_val.comp H.continuous
  have hE : ContinuousOn E V :=
    continuousOn_iff_continuous_restrict.mpr hf
  have hqV : (q,t)∈V := ⟨mem_univ _,lt_of_lt_of_le ha hqt.2.1,
    lt_of_le_of_lt hqt.2.2 hb⟩
  have hPair : Continuous (fun t : ℝ => (q,t)) := by fun_prop
  have hAt : ContinuousAt (fun t : ℝ => E (q,t)) t :=
    (hE.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hqV)).comp
      hPair.continuousAt
  have htCl : t∈closure (Ioo a b) := by
    rw [closure_Ioo (ne_of_lt hab)]
    exact hqt.2
  apply closure_mono _ (mem_closure_image hAt htCl)
  rintro z ⟨s,hs,rfl⟩
  exact ⟨(q,s),⟨mem_univ _,hs⟩,rfl⟩

theorem normal_time_interval_frontier
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ)
    (hV : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (a b : ℝ) (hab : a<b) (ha : -δ<a) (hb : b<δ) :
    frontier (E '' ((univ : Set Q) ×ˢ Ioo a b)) =
      range (fun q : Q => E (q,a)) ∪ range (fun q : Q => E (q,b)) := by
  have hSub : Ioo a b ⊆ Ioo (-δ) δ := by
    intro t ht
    exact ⟨lt_trans ha ht.1,lt_trans ht.2 hb⟩
  have hOpen := normal_time_image_isOpen E δ hV H hH a b hSub
  have hClosure := normal_time_interval_closure E δ H hH a b hab ha hb
  have hF : frontier (E '' ((univ : Set Q) ×ˢ Ioo a b)) =
      (E '' ((univ : Set Q) ×ˢ Icc a b)) ∩
        (E '' ((univ : Set Q) ×ˢ Ioo a b))ᶜ := by
    rw [frontier_eq_closure_inter_closure,hOpen.isClosed_compl.closure_eq,hClosure]
  have hInj := normal_time_image_injective E δ H hH
  have hEndpoint (q : Q) (c : ℝ) (hc : c=a ∨ c=b) :
      E (q,c)∈frontier (E '' ((univ : Set Q) ×ˢ Ioo a b)) := by
    have hct : c∈Icc a b := by rcases hc with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
    have hqV : (q,c)∈((univ : Set Q) ×ˢ Ioo (-δ) δ) :=
      ⟨mem_univ _,lt_of_lt_of_le ha hct.1,lt_of_le_of_lt hct.2 hb⟩
    rw [hF]
    refine ⟨⟨(q,c),⟨mem_univ _,hct⟩,rfl⟩,?_⟩
    rintro ⟨z,hz,hzE⟩
    have hzEq := hInj ⟨mem_univ _,hSub hz.2⟩ hqV hzE
    have htime := congrArg Prod.snd hzEq
    rcases hc with hc|hc
    · have hlt : a<z.2 := hz.2.1
      rw [hc] at htime
      exact (ne_of_gt hlt) htime
    · have hlt : z.2<b := hz.2.2
      rw [hc] at htime
      exact (ne_of_lt hlt) htime
  ext y
  constructor
  · intro hy
    rw [hF] at hy
    obtain ⟨⟨q,t⟩,hqt,rfl⟩ := hy.1
    by_cases ht : t=a
    · exact Or.inl ⟨q,by rw [ht]⟩
    · have hgt : a<t := by
        rcases lt_or_eq_of_le hqt.2.1 with hlt|heq
        · exact hlt
        · exact False.elim (ht heq.symm)
      have hble : b≤t := by
        apply le_of_not_gt
        intro htb
        exact hy.2 ⟨(q,t),⟨mem_univ _,hgt,htb⟩,rfl⟩
      have htb : t=b := le_antisymm hqt.2.2 hble
      exact Or.inr ⟨q,by rw [htb]⟩
  · rintro (⟨q,rfl⟩|⟨q,rfl⟩)
    · exact hEndpoint q a (Or.inl rfl)
    · exact hEndpoint q b (Or.inr rfl)

end WeightedCalderon.GreenSource
