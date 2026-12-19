module
public import LocalClosedHalfspaceAmbientExtension
import Mathlib.Tactic
/-! The SAME genuine compact ambient C-infinity extension on a local closed
UPPER halfspace. An actual smooth normal-coordinate involution transports the
proved local lower-halfspace construction; support, whole-compact neighbourhood
and scalar equality are all transported explicitly.
Codex AI; attributed lower-halfspace smooth-jet realization reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compact_smooth_extension_near_local_upper_halfspace
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K U : Set (P×ℝ)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (f : P×ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (((univ : Set P)×ˢIci (0 : ℝ))∩U)) :
    ∃ V : Set (P×ℝ),IsOpen V ∧ K⊆V ∧ V⊆U ∧
      ∃ F : P×ℝ → ℝ,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
        tsupport F⊆U ∧ EqOn F f (V∩((univ : Set P)×ˢIci (0 : ℝ))) := by
  let J : (P×ℝ) ≃ₜ (P×ℝ) :=
    { toFun := fun q => (q.1,-q.2)
      invFun := fun q => (q.1,-q.2)
      left_inv := by intro q;exact Prod.ext rfl (neg_neg q.2)
      right_inv := by intro q;exact Prod.ext rfl (neg_neg q.2)
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  have hJ : ContDiff ℝ ∞ J := contDiff_fst.prodMk contDiff_snd.neg
  have hJJ (q : P×ℝ) : J (J q)=q := by
    change (q.1,- -q.2)=q
    exact Prod.ext rfl (neg_neg q.2)
  let Uj : Set (P×ℝ) := J ⁻¹' U
  have hUj : IsOpen Uj := hU.preimage J.continuous
  have hKj : IsCompact (J '' K) := hK.image J.continuous
  have hKjU : J '' K⊆Uj := by
    rintro q ⟨x,hx,rfl⟩
    change J (J x)∈U
    simpa only [hJJ] using hKU hx
  have hMap : MapsTo J (lowerHalfSpace P∩Uj) (((univ : Set P)×ˢIci (0 : ℝ))∩U) := by
    intro q hq
    refine ⟨⟨mem_univ _,?_⟩,hq.2⟩
    change 0≤-q.2
    exact neg_nonneg.mpr hq.1.2
  have hfJ : ContDiffOn ℝ ∞ (f∘J) (lowerHalfSpace P∩Uj) :=
    hf.comp hJ.contDiffOn hMap
  obtain ⟨V,hV,hKV,hVU,F,hF,hFc,hFU,hEq⟩ :=
    exists_compact_smooth_extension_near_local_halfspace (J '' K) Uj hKj hUj hKjU
      (f∘J) hfJ
  have hSupport : tsupport (F∘J)⊆J ⁻¹' tsupport F := by
    apply closure_minimal _ ((isClosed_tsupport F).preimage J.continuous)
    intro q hq
    exact subset_tsupport F hq
  refine ⟨J ⁻¹' V,hV.preimage J.continuous,?_,?_,F∘J,hF.comp hJ,
    hFc.comp_homeomorph J,?_,?_⟩
  · intro q hq
    exact hKV ⟨q,hq,rfl⟩
  · intro q hq
    have hh := hVU hq
    change J (J q)∈U at hh
    simpa only [hJJ] using hh
  · intro q hq
    have hh := hFU (hSupport hq)
    change J (J q)∈U at hh
    simpa only [hJJ] using hh
  · intro q hq
    have hlower : J q∈lowerHalfSpace P := by
      refine ⟨mem_univ _,?_⟩
      change -q.2≤0
      exact neg_nonpos.mpr hq.2.2
    have hh := hEq ⟨hq.1,hlower⟩
    change F (J q)=f (J (J q)) at hh
    simpa only [Function.comp_apply,hJJ] using hh

end WeightedCalderon.InterfaceGluing
