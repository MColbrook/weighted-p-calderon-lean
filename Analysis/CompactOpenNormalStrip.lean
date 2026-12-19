module
public import Proof.CalderonN.GeodesicFlow
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-! Compact topology for the actual physical normal strip. Local genuine chart
time-images yield an OPEN image at one uniform width. A genuine continuous
injection on the compact CLOSED strip then constructs a homeomorphism on its
open substrip. No global open-image or inverse certificate is assumed.
New assembly Codex AI; pinned Mathlib compact-to-Hausdorff
embedding and attributed CalderonN compact zero-slice tube proof reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem exists_uniform_open_strip_images_of_local_time_images
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace Y]
    (E : Q × ℝ → Y)
    (hLocal : ∀ x : Q,∃ U : Set (Q × ℝ),IsOpen U ∧ (x,0)∈U ∧
      ∀ a b : ℝ,IsOpen (E '' (U ∩ {q | q.2∈Ioo a b}))) :
    ∃ d : ℝ,0<d ∧ ∀ δ : ℝ,0<δ → δ≤d →
      IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)) := by
  classical
  choose U hU hxU hOpen using hLocal
  let W : Set (Q × ℝ) := ⋃ x : Q,U x
  have hW : IsOpen W := isOpen_iUnion hU
  have hz : (univ : Set Q) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    have ht0 : t=0 := ht
    subst t
    exact mem_iUnion.mpr ⟨x,hxU x⟩
  obtain ⟨d,hd,hTube⟩ := CalderonN.exists_closedBall_of_compact_zeroSlice
    (isCompact_univ : IsCompact (univ : Set Q)) hW hz
  refine ⟨d,hd,fun δ hδ hδd => ?_⟩
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨q,hq,rfl⟩
  have hqt : q.2∈closedBall (0 : ℝ) d := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr hq.2).le.trans hδd
  have hqW : q∈W := hTube ⟨mem_univ _,hqt⟩
  obtain ⟨x,hqx⟩ := mem_iUnion.mp hqW
  refine ⟨E '' (U x ∩ {p | p.2∈Ioo (-δ) δ}),?_,hOpen x (-δ) δ,?_⟩
  · rintro y ⟨p,hp,rfl⟩
    exact ⟨p,⟨mem_univ _,hp.2⟩,rfl⟩
  · exact ⟨q,⟨hqx,hq.2⟩,rfl⟩

theorem exists_homeomorph_open_strip_of_compact_injective_closed_strip
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace Y] [T2Space Y]
    (E : Q × ℝ → Y) (hE : Continuous E) (δ : ℝ)
    (hInj : InjOn E ((univ : Set Q) ×ˢ Icc (-δ) δ)) :
    ∃ H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
        (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)),
      ∀ q, (H q : Y)=E (q : Q × ℝ) := by
  let K : Set (Q × ℝ) := univ ×ˢ Icc (-δ) δ
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : K → Y := fun q => E q
  have hfK : IsEmbedding fK := (hE.comp continuous_subtype_val).isClosedEmbedding
    (by intro u v huv;exact Subtype.ext (hInj u.property v.property huv)) |>.isEmbedding
  let inc : V → K := fun q => ⟨q,⟨mem_univ _,⟨q.property.2.1.le,q.property.2.2.le⟩⟩⟩
  have hComp : IsEmbedding ((Subtype.val : K → Q × ℝ) ∘ inc) := by
    change IsEmbedding (Subtype.val : V → Q × ℝ)
    exact IsEmbedding.subtypeVal
  have hInc : IsEmbedding inc := IsEmbedding.subtypeVal.of_comp_iff.mp hComp
  have hfV : IsEmbedding (fun q : V => E (q : Q × ℝ)) := hfK.comp hInc
  have hRange : range (fun q : V => E (q : Q × ℝ))=E '' V := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q,q.property,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq⟩,rfl⟩
  refine ⟨hfV.toHomeomorph.trans (Homeomorph.setCongr hRange),fun q => rfl⟩

end WeightedCalderon.GreenSource
