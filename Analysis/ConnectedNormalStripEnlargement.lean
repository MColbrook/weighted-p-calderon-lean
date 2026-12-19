module
public import ActualNormalStripImages
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-! The half-width enlargement is genuinely connected, even when the
frontier itself has several components. Every normal fibre meets the original
connected domain at a positive time. No connectedness certificate for the
enlargement is supplied. Codex AI; pinned Mathlib
connected-image and union proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem normal_strip_enlargement_isConnected
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ) (hδ : 0<δ)
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (Ω : Set Y) (hΩ : IsConnected Ω)
    (hSide : ∀ q∈((univ : Set Q) ×ˢ Ioo (-δ) δ),(E q∈Ω ↔ 0<q.2)) :
    IsConnected (Ω ∪ E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) (δ/2))) := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  let T : Set ℝ := Ioo (-δ/2) (δ/2)
  have hf : Continuous (fun q : V => E (q : Q × ℝ)) := by
    have hEq : (fun q : V => E (q : Q × ℝ)) = fun q : V => (H q : Y) :=
      funext fun q => (hH q).symm
    rw [hEq]
    exact continuous_subtype_val.comp H.continuous
  have hE : ContinuousOn E V :=
    continuousOn_iff_continuous_restrict.mpr hf
  have hFib (q : Q) : IsPreconnected (E '' (({q} : Set Q) ×ˢ T)) := by
    apply (isPreconnected_singleton.prod isPreconnected_Ioo).image
    apply hE.mono
    intro z hz
    refine ⟨mem_univ _,?_,?_⟩ <;> linarith [hz.2.1,hz.2.2]
  have hMeet (q : Q) : (Ω ∩ E '' (({q} : Set Q) ×ˢ T)).Nonempty := by
    refine ⟨E (q,δ/4),?_,⟨(q,δ/4),⟨by simp,?_,?_⟩,rfl⟩⟩
    · apply (hSide (q,δ/4) ⟨mem_univ _,by constructor <;> linarith⟩).mpr
      linarith
    · linarith
    · linarith
  let S : Option Q → Set Y
    | none => Ω
    | some q => Ω ∪ E '' (({q} : Set Q) ×ˢ T)
  obtain ⟨x,hx⟩ := hΩ.nonempty
  have hCommon : (⋂ i,S i).Nonempty := by
    refine ⟨x,mem_iInter.mpr ?_⟩
    intro i
    cases i with
    | none => exact hx
    | some q => exact Or.inl hx
  have hS : ∀ i,IsPreconnected (S i) := by
    intro i
    cases i with
    | none => exact hΩ.isPreconnected
    | some q => exact hΩ.isPreconnected.union' (hMeet q) (hFib q)
  have hUnion : (⋃ i,S i)=Ω∪E '' ((univ : Set Q) ×ˢ T) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      cases i with
      | none => exact Or.inl hi
      | some q =>
        rcases hi with hi|⟨z,hz,rfl⟩
        · exact Or.inl hi
        · exact Or.inr ⟨z,⟨mem_univ _,hz.2⟩,rfl⟩
    · intro hy
      rcases hy with hy|⟨⟨q,t⟩,hqt,rfl⟩
      · exact mem_iUnion.mpr ⟨none,hy⟩
      · exact mem_iUnion.mpr ⟨some q,Or.inr ⟨(q,t),⟨by simp,hqt.2⟩,rfl⟩⟩
  refine ⟨⟨x,Or.inl hx⟩,?_⟩
  rw [←hUnion]
  exact isPreconnected_iUnion hCommon hS

end WeightedCalderon.GreenSource
