module
public import CompactOpenNormalStrip
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-! Genuine time-strip geometry for the accepted physical normal collar.
The existing homeomorphism realizes the actual endpoint function; its
substrip images are open and closed smaller strips have compact image.
The true negative-time image is outside the closure of the physical domain.
New assembly by Codex AI; attributed compact collar
and pinned Mathlib topology proofs are reused. No new domain, smooth outer
boundary, Sobolev trace or Green comparison is assumed or claimed here. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem normal_time_image_isOpen
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ)
    (hU : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (a b : ℝ) (hab : Ioo a b ⊆ Ioo (-δ) δ) :
    IsOpen (E '' ((univ : Set Q) ×ˢ Ioo a b)) := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  let W : Set V := {q | (q : Q × ℝ).2∈Ioo a b}
  have hW : IsOpen W :=
    isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  have hEq : E '' ((univ : Set Q) ×ˢ Ioo a b) =
      (Subtype.val : (E '' V) → Y) '' (H '' W) := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hv : q∈V := ⟨mem_univ _,hab hq.2⟩
      exact ⟨H ⟨q,hv⟩,⟨⟨q,hv⟩,hq.2,rfl⟩,hH ⟨q,hv⟩⟩
    · rintro ⟨z,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨q,⟨mem_univ _,hq⟩,(hH q).symm⟩
  rw [hEq]
  exact hU.isOpenMap_subtype_val _ (H.isOpenMap _ hW)

theorem normal_closed_time_image_isCompact
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ)
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (a b : ℝ) (ha : -δ<a) (hb : b<δ) :
    IsCompact (E '' ((univ : Set Q) ×ˢ Icc a b)) := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hf : Continuous (fun q : V => E (q : Q × ℝ)) := by
    have hEq : (fun q : V => E (q : Q × ℝ)) = fun q : V => (H q : Y) :=
      funext fun q => (hH q).symm
    rw [hEq]
    exact continuous_subtype_val.comp H.continuous
  have hE : ContinuousOn E V :=
    continuousOn_iff_continuous_restrict.mpr hf
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply hE.mono
  intro q hq
  exact ⟨mem_univ _,lt_of_lt_of_le ha hq.2.1,lt_of_le_of_lt hq.2.2 hb⟩

theorem normal_time_image_injective
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ)
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ)) :
    InjOn E ((univ : Set Q) ×ˢ Ioo (-δ) δ) := by
  intro u hu v hv huv
  have hh : H ⟨u,hu⟩ = H ⟨v,hv⟩ :=
    Subtype.ext ((hH ⟨u,hu⟩).trans (huv.trans (hH ⟨v,hv⟩).symm))
  exact congrArg Subtype.val (H.injective hh)

theorem normal_negative_time_image_disjoint_closure
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ) (hδ : 0<δ)
    (hU : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (Ω : Set Y)
    (hSide : ∀ q∈((univ : Set Q) ×ˢ Ioo (-δ) δ),(E q∈Ω ↔ 0<q.2))
    (a : ℝ) (ha : -δ≤a) :
    Disjoint (E '' ((univ : Set Q) ×ˢ Ioo a 0)) (closure Ω) := by
  let C : Set Y := E '' ((univ : Set Q) ×ˢ Ioo a 0)
  have hSub : Ioo a 0 ⊆ Ioo (-δ) δ := by
    intro t ht
    exact ⟨lt_of_le_of_lt ha ht.1,lt_trans ht.2 hδ⟩
  have hC : IsOpen C := normal_time_image_isOpen E δ hU H hH a 0 hSub
  have hAvoid : Ω⊆Cᶜ := by
    intro x hx
    rintro ⟨q,hq,rfl⟩
    have hpos := (hSide q ⟨mem_univ _,hSub hq.2⟩).mp hx
    exact (lt_irrefl (0 : ℝ)) (lt_trans hpos hq.2.2)
  have hCl : closure Ω⊆Cᶜ := closure_minimal hAvoid hC.isClosed_compl
  exact disjoint_left.mpr fun x hx hxCl => hCl hxCl hx

end WeightedCalderon.GreenSource
