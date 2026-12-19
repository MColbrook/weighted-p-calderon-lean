module
public import ActualNormalStripImages
import Mathlib.Tactic

/-! The actual inverse normal coordinate characterizes the enlarged domain
on the ENTIRE original open strip. Endpoint injectivity, the physical side
and the literal half-width union prove the strict height inequality.
Codex AI; prior actual collar proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem normal_strip_enlargement_mem_iff
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ) (hδ : 0<δ)
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (Ω : Set Y)
    (hSide : ∀ q∈((univ : Set Q) ×ˢ Ioo (-δ) δ),(E q∈Ω ↔ 0<q.2))
    (q : Q × ℝ) (hq : q∈((univ : Set Q) ×ˢ Ioo (-δ) δ)) :
    E q∈Ω∪E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) (δ/2)) ↔ -δ/2<q.2 := by
  have hInj := normal_time_image_injective E δ H hH
  have hJV : ((univ : Set Q) ×ˢ Ioo (-δ/2) (δ/2)) ⊆
      ((univ : Set Q) ×ˢ Ioo (-δ) δ) := by
    intro z hz
    refine ⟨mem_univ _,?_,?_⟩ <;> linarith [hz.2.1,hz.2.2]
  constructor
  · rintro (hΩ|⟨z,hz,hzE⟩)
    · have hpos := (hSide q hq).mp hΩ
      linarith
    · have hzq := hInj (hJV hz) hq hzE
      subst z
      exact hz.2.1
  · intro ht
    by_cases hpos : 0<q.2
    · exact Or.inl ((hSide q hq).mpr hpos)
    · exact Or.inr ⟨q,⟨mem_univ _,ht,
        lt_of_le_of_lt (le_of_not_gt hpos) (half_pos hδ)⟩,rfl⟩

end WeightedCalderon.GreenSource
