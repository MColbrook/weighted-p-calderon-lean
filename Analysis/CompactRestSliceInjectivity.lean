module
public import Proof.CalderonN.GeodesicFlow
import Mathlib.Tactic

/-! Compact uniform injectivity from genuine local injectivity along an
embedded rest slice. Pairs with distinct feet are separated by the true rest
map; equal-foot pairs lie in a real local injective neighborhood. Compactness
then constructs ONE positive width for all pairs simultaneously. This generic
lemma does not assume a desired uniform collar. Actual source local injective
neighborhoods will be derived from the checked physical IFT charts separately.
New Codex AI; attributed pinned compact zero-slice tube
lemma and Mathlib compact topology are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem exists_uniform_injective_width_of_compact_rest_slice
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace Y] [T2Space Y]
    (ι : Q → Y) (hι : Function.Injective ι)
    (E : Q × ℝ → Y) (hE : Continuous E)
    (hRest : ∀ x : Q,E (x,0)=ι x)
    (hLocal : ∀ x : Q,∃ U : Set (Q × ℝ),IsOpen U ∧ (x,0)∈U ∧ InjOn E U) :
    ∃ δ : ℝ,0 < δ ∧ InjOn E ((univ : Set Q) ×ˢ Icc (-δ) δ) := by
  let C : Set ((Q × Q) × (ℝ × ℝ)) := {q |
    E (q.1.1,q.2.1)=E (q.1.2,q.2.2) → (q.1.1,q.2.1)=(q.1.2,q.2.2)}
  have hfst : Continuous (fun q : (Q × Q) × (ℝ × ℝ) => (q.1.1,q.2.1)) :=
    continuous_fst.fst.prodMk continuous_snd.fst
  have hsnd : Continuous (fun q : (Q × Q) × (ℝ × ℝ) => (q.1.2,q.2.2)) :=
    continuous_fst.snd.prodMk continuous_snd.snd
  have hz : (univ : Set (Q × Q)) ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ interior C := by
    rintro ⟨⟨x,y⟩,v⟩ ⟨_,hv⟩
    have hv0 : v=0 := hv
    subst v
    by_cases hxy : x=y
    · subst y
      obtain ⟨U,hU,hxU,hInj⟩ := hLocal x
      let W := (fun q : (Q × Q) × (ℝ × ℝ) => (q.1.1,q.2.1)) ⁻¹' U ∩
        (fun q : (Q × Q) × (ℝ × ℝ) => (q.1.2,q.2.2)) ⁻¹' U
      have hW : IsOpen W := (hU.preimage hfst).inter (hU.preimage hsnd)
      have hWC : W ⊆ C := by intro q hq he;exact hInj hq.1 hq.2 he
      have hxW : ((x,x),(0 : ℝ × ℝ))∈interior W := by rw [hW.interior_eq];exact ⟨hxU,hxU⟩
      exact interior_mono hWC hxW
    · let W := {q : (Q × Q) × (ℝ × ℝ) | E (q.1.1,q.2.1)≠E (q.1.2,q.2.2)}
      have hW : IsOpen W := isOpen_ne_fun (hE.comp hfst) (hE.comp hsnd)
      have hWC : W ⊆ C := by intro q hq he;exact False.elim (hq he)
      have hxW : ((x,y),(0 : ℝ × ℝ))∈interior W := by
        rw [hW.interior_eq]
        change E (x,0)≠E (y,0)
        rw [hRest,hRest]
        exact fun he => hxy (hι he)
      exact interior_mono hWC hxW
  obtain ⟨δ,hδ,hTube⟩ := CalderonN.exists_closedBall_of_compact_zeroSlice
    (isCompact_univ : IsCompact (univ : Set (Q × Q))) isOpen_interior hz
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv he
  have ht : (u.2,v.2)∈closedBall (0 : ℝ × ℝ) δ := by
    rw [mem_closedBall,Prod.dist_eq]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero] using
      (max_le (abs_le.mpr hu.2) (abs_le.mpr hv.2))
  have hC : ((u.1,v.1),(u.2,v.2))∈C :=
    interior_subset (hTube ⟨mem_univ _,ht⟩)
  exact hC he

end WeightedCalderon.GreenSource
