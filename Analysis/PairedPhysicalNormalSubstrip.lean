module
public import ActualNormalStripImages
public import PhysicalCollarTransitionIdentities
import Mathlib.Tactic

/-! SAME-parameter paired collar maps carry true open/closed time
substrips to one another. The negative half-width exterior rooms and
their compact closures lie inside the actual full signed collar
domains; the desired exterior image is PROVED from the original
homeomorphism realization, not supplied. Codex AI,
reusing attributed actual compact/open strip and same-parameter proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Q : Type*} [TopologicalSpace Q]

theorem actual_paired_normal_substrip_image
    (E1 E2 : Q×ℝ → X n) (δ : ℝ)
    (H1 : ((univ : Set Q)×ˢIoo (-δ) δ) ≃ₜ
      (E1 '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (H2 : ((univ : Set Q)×ˢIoo (-δ) δ) ≃ₜ
      (E2 '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (hH1 : ∀ q,(H1 q : X n)=E1 (q : Q×ℝ))
    (hH2 : ∀ q,(H2 q : X n)=E2 (q : Q×ℝ))
    (a b : ℝ) (hab : Ioo a b⊆Ioo (-δ) δ) :
    physicalCollarTransition (H1.symm.trans H2) ''
      (E1 '' ((univ : Set Q)×ˢIoo a b)) =
        E2 '' ((univ : Set Q)×ˢIoo a b) := by
  have hSame (q : Q×ℝ) (hq : q∈((univ : Set Q)×ˢIoo (-δ) δ)) :
      physicalCollarTransition (H1.symm.trans H2) (E1 q)=E2 q := by
    simpa only [hH1,hH2] using
      physicalCollarTransition_same_parameter H1 H2 ⟨q,hq⟩
  ext y
  constructor
  · rintro ⟨x,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,(hSame q ⟨mem_univ _,hab hq.2⟩).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨E1 q,mem_image_of_mem E1 hq,hSame q ⟨mem_univ _,hab hq.2⟩⟩

theorem actual_paired_normal_negative_rooms
    [CompactSpace Q]
    (E1 E2 : Q×ℝ → X n) (δ : ℝ) (hδ : 0<δ)
    (hU1 : IsOpen (E1 '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (hU2 : IsOpen (E2 '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (H1 : ((univ : Set Q)×ˢIoo (-δ) δ) ≃ₜ
      (E1 '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (H2 : ((univ : Set Q)×ˢIoo (-δ) δ) ≃ₜ
      (E2 '' ((univ : Set Q)×ˢIoo (-δ) δ)))
    (hH1 : ∀ q,(H1 q : X n)=E1 (q : Q×ℝ))
    (hH2 : ∀ q,(H2 q : X n)=E2 (q : Q×ℝ))
    (Ω : Set (X n))
    (hSide1 : ∀ q∈((univ : Set Q)×ˢIoo (-δ) δ),(E1 q∈Ω ↔ 0<q.2))
    (hSide2 : ∀ q∈((univ : Set Q)×ˢIoo (-δ) δ),(E2 q∈Ω ↔ 0<q.2)) :
    let O1 := E1 '' ((univ : Set Q)×ˢIoo (-δ/2) 0)
    let O2 := E2 '' ((univ : Set Q)×ˢIoo (-δ/2) 0)
    let K1 := E1 '' ((univ : Set Q)×ˢIcc (-δ/2) 0)
    let K2 := E2 '' ((univ : Set Q)×ˢIcc (-δ/2) 0)
    IsOpen O1 ∧ IsOpen O2 ∧ IsCompact K1 ∧ IsCompact K2 ∧
    closure O1⊆K1 ∧ closure O2⊆K2 ∧
    K1⊆E1 '' ((univ : Set Q)×ˢIoo (-δ) δ) ∧
    K2⊆E2 '' ((univ : Set Q)×ˢIoo (-δ) δ) ∧
    Bornology.IsBounded O1 ∧ Bornology.IsBounded O2 ∧
    Disjoint O1 (closure Ω) ∧ Disjoint O2 (closure Ω) ∧
    physicalCollarTransition (H1.symm.trans H2) '' O1=O2 ∧
    physicalCollarTransition (H2.symm.trans H1) '' O2=O1 := by
  dsimp only
  have hOpen : Ioo (-δ/2) 0⊆Ioo (-δ) δ := by
    intro t ht
    exact ⟨by linarith [ht.1],lt_trans ht.2 hδ⟩
  have hClosed : Icc (-δ/2) 0⊆Ioo (-δ) δ := by
    intro t ht
    exact ⟨by linarith [ht.1],lt_of_le_of_lt ht.2 hδ⟩
  have hK1 := normal_closed_time_image_isCompact E1 δ H1 hH1 (-δ/2) 0
    (by linarith) hδ
  have hK2 := normal_closed_time_image_isCompact E2 δ H2 hH2 (-δ/2) 0
    (by linarith) hδ
  have hOC : ((univ : Set Q)×ˢIoo (-δ/2) 0)⊆univ×ˢIcc (-δ/2) 0 :=
    fun _ hx => ⟨mem_univ _,hx.2.1.le,hx.2.2.le⟩
  have hCF : ((univ : Set Q)×ˢIcc (-δ/2) 0)⊆univ×ˢIoo (-δ) δ :=
    fun _ hx => ⟨mem_univ _,hClosed hx.2⟩
  exact ⟨normal_time_image_isOpen E1 δ hU1 H1 hH1 (-δ/2) 0 hOpen,
    normal_time_image_isOpen E2 δ hU2 H2 hH2 (-δ/2) 0 hOpen,
    hK1,hK2,closure_minimal (image_mono hOC) hK1.isClosed,
    closure_minimal (image_mono hOC) hK2.isClosed,
    image_mono hCF,image_mono hCF,
    hK1.isBounded.subset (image_mono hOC),hK2.isBounded.subset (image_mono hOC),
    normal_negative_time_image_disjoint_closure E1 δ hδ hU1 H1 hH1 Ω hSide1 (-δ/2)
      (by linarith),
    normal_negative_time_image_disjoint_closure E2 δ hδ hU2 H2 hH2 Ω hSide2 (-δ/2)
      (by linarith),
    actual_paired_normal_substrip_image E1 E2 δ H1 H2 hH1 hH2 (-δ/2) 0 hOpen,
    actual_paired_normal_substrip_image E2 E1 δ H2 H1 hH2 hH1 (-δ/2) 0 hOpen⟩

end WeightedCalderon.GreenSource
