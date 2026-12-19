module
public import LocalUpperHalfspaceAmbientExtension
public import PDE.Spaces.Sobolev.Boundary.Geometry.TangentialNormal
import Mathlib.Tactic
/-! ONE genuine local smooth ambient extension in the native Euclidean last-
coordinate upper halfspace. Uses the actual pinned PDEAtlas continuous linear
tangential/normal equivalence, not a change of norm or an asserted extension.
Codex AI; lower/upper smooth-jet construction and PDEAtlas Team
Apache-2.0 coordinate geometry reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set SobolevSpace.Trace.HalfSpace
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_compact_smooth_extension_near_local_closed_coordinate_halfspace
    {m : ℕ}
    (K U : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiffOn ℝ ∞ f ({x | 0≤x (Fin.last m)}∩U)) :
    ∃ V : Set (EuclideanSpace ℝ (Fin (m+1))),
      IsOpen V ∧ K⊆V ∧ V⊆U ∧
      ∃ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F⊆U ∧
        EqOn F f (V∩{x | 0≤x (Fin.last m)}) := by
  let T := tangentialNormalContinuousLinearEquiv (n := m)
  let Uj := T.symm ⁻¹' U
  have hUj : IsOpen Uj := hU.preimage T.symm.continuous
  have hKj : IsCompact (T '' K) := hK.image T.continuous
  have hKjU : T '' K⊆Uj := by
    rintro q ⟨x,hx,rfl⟩
    change T.symm (T x)∈U
    simpa only [T.symm_apply_apply] using hKU hx
  have hMap : MapsTo T.symm (((univ : Set (EuclideanSpace ℝ (Fin m)))×ˢIci (0 : ℝ))∩Uj)
      ({x | 0≤x (Fin.last m)}∩U) := by
    intro q hq
    refine ⟨?_,hq.2⟩
    simpa only [T,tangentialNormalContinuousLinearEquiv_symm_apply,
      mem_ofPred_eq,joinTangentialNormal_last,mem_Ici] using hq.1.2
  have hfJ := hf.comp T.symm.contDiff.contDiffOn hMap
  obtain ⟨V,hV,hKV,hVU,F,hF,hFc,hFU,hEq⟩ :=
    exists_compact_smooth_extension_near_local_upper_halfspace
      (T '' K) Uj hKj hUj hKjU (f∘T.symm) hfJ
  have hSupport : tsupport (F∘T)⊆T ⁻¹' tsupport F := by
    apply closure_minimal _ ((isClosed_tsupport F).preimage T.continuous)
    intro q hq
    exact subset_tsupport F hq
  refine ⟨T ⁻¹' V,hV.preimage T.continuous,?_,?_,F∘T,hF.comp T.contDiff,
    hFc.comp_homeomorph T.toHomeomorph,?_,?_⟩
  · intro q hq
    exact hKV ⟨q,hq,rfl⟩
  · intro q hq
    have hh := hVU hq
    change T.symm (T q)∈U at hh
    simpa only [T.symm_apply_apply] using hh
  · intro q hq
    have hh := hFU (hSupport hq)
    change T.symm (T q)∈U at hh
    simpa only [T.symm_apply_apply] using hh
  · intro q hq
    have hupper : T q∈(univ : Set (EuclideanSpace ℝ (Fin m)))×ˢIci (0 : ℝ) := by
      refine ⟨mem_univ _,?_⟩
      exact hq.2
    have hh := hEq ⟨hq.1,hupper⟩
    change F (T q)=f (T.symm (T q)) at hh
    simpa only [Function.comp_apply,T.symm_apply_apply] using hh

end WeightedCalderon.InterfaceGluing
