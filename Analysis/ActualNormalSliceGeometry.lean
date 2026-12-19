module
public import ActualNormalStripImages
import Mathlib.Tactic
/-! Actual compactness and separation of a true normal time face.
Both follow from the genuine strip homeomorphism/injectivity;
no compact-face or separated-boundary certificate is supplied.
Codex AI; attributed actual compact
strip and Mathlib product/injection proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n : ℕ} {Q : Type*} [TopologicalSpace Q]

theorem actual_normal_time_slice_isCompact [CompactSpace Q]
    (E : Q×ℝ→X n) (δ : ℝ)
    (H : ((univ : Set Q)×ˢIoo (-δ) δ)≃ₜ
      (E '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (hH : ∀ q,(H q : X n)=E (q : Q×ℝ))
    (t : ℝ) (ht : t∈Ioo (-δ) δ) :
    IsCompact (range (fun q : Q => E (q,t))) := by
  have hc := normal_closed_time_image_isCompact E δ H hH t t ht.1 ht.2
  have heq : E '' ((univ : Set Q)×ˢIcc t t)=range (fun q : Q => E (q,t)) := by
    ext y
    constructor
    · rintro ⟨⟨q,s⟩,⟨_,hs₁,hs₂⟩,rfl⟩
      have hs : s=t := le_antisymm hs₂ hs₁
      subst s
      exact ⟨q,rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨(q,t),⟨mem_univ _,le_rfl,le_rfl⟩,rfl⟩
  exact heq ▸ hc

theorem actual_negative_time_slice_disjoint_zero_slice
    (E : Q×ℝ→X n) (δ : ℝ) (hδ : 0<δ)
    (H : ((univ : Set Q)×ˢIoo (-δ) δ)≃ₜ
      (E '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (hH : ∀ q,(H q : X n)=E (q : Q×ℝ))
    (t : ℝ) (ht : t∈Ioo (-δ) 0) :
    Disjoint (range (fun q : Q => E (q,t))) (range (fun q : Q => E (q,0))) := by
  apply disjoint_left.mpr
  rintro y ⟨q,hq⟩ ⟨q₀,hq₀⟩
  have heq : (q,t)=(q₀,0) :=
    normal_time_image_injective E δ H hH
      ⟨mem_univ _,ht.1,lt_trans ht.2 hδ⟩
      ⟨mem_univ _,neg_lt_zero.mpr hδ,hδ⟩ (hq.trans hq₀.symm)
  exact (ne_of_lt ht.2) (congrArg Prod.snd heq)

end WeightedCalderon.GreenSource
