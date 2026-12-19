module
public import SourceExtension
public import PhysicalLocalDiffeomorphismEnergy
import Mathlib.Tactic

/-! A genuine smooth LOCAL physical diffeomorphism has, near ANY compact
subset of its source, actual globally smooth total map representatives
that form a new partial homeomorphism. The new source and target are
bounded and the true forward/inverse germs are unchanged there.
This supplies the real global-map prerequisite of the pinned bounded
Sobolev pullback; it is not a global diffeomorphism of the original
domain. Codex AI; actual compact cutoff and
Mathlib smooth locality/partial-homeomorphism proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem exists_actual_global_smooth_map_near_compact
    (U : Set (X n)) (hU : IsOpen U)
    (f : X n → X n) (hf : ContDiffOn ℝ ∞ f U)
    (K : Set (X n)) (hK : IsCompact K) (hKU : K⊆U) :
    ∃ (V : Set (X n)) (G : X n → X n),
      IsOpen V ∧ K⊆V ∧ V⊆U ∧ closure V⊆U ∧ Bornology.IsBounded V ∧
      ContDiff ℝ ∞ G ∧ EqOn G f V := by
  obtain ⟨χ,V,hχ,hχc,hχU,hV,hKV,hVU,hOne,hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K U hK hU hKU
  let G : X n → X n := fun x => χ x • f x
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x∈U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hxU))
    · have hxK : x∉tsupport χ := fun hx => hxU (hχU hx)
      have he : G=ᶠ[𝓝 x]fun _ => (0 : X n) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxK] with y hy
        change χ y • f y=0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hVSupport : V⊆tsupport χ := by
    intro x hx
    exact subset_tsupport χ (by change χ x≠0; rw [hOne hx]; exact one_ne_zero)
  have hVClosure : closure V⊆U :=
    (closure_minimal hVSupport (isClosed_tsupport χ)).trans hχU
  refine ⟨V,G,hV,hKV,hVU,hVClosure,hχc.isBounded.subset hVSupport,hG,?_⟩
  intro x hx
  change χ x • f x=f x
  rw [hOne hx,one_smul]

theorem exists_actual_bounded_global_smooth_local_diffeomorphism
    (F : OpenPartialHomeomorph (X n) (X n))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hFi : ContDiffOn ℝ ∞ F.symm F.target)
    (K : Set (X n)) (hK : IsCompact K) (hKF : K⊆F.source) :
    ∃ E : OpenPartialHomeomorph (X n) (X n),
      K⊆E.source ∧ E.source⊆F.source ∧ E.target⊆F.target ∧
      closure E.source⊆F.source ∧ closure E.target⊆F.target ∧
      Bornology.IsBounded E.source ∧ Bornology.IsBounded E.target ∧
      ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
      EqOn E F E.source ∧ EqOn E.symm F.symm E.target := by
  obtain ⟨V,G,hV,hKV,hVF,hVClosure,hVb,hG,hGF⟩ :=
    exists_actual_global_smooth_map_near_compact F.source F.open_source F hF K hK hKF
  have hImage : IsCompact (F '' K) := hK.image_of_continuousOn (F.continuousOn.mono hKF)
  have hImageTarget : F '' K⊆F.target := by
    rintro y ⟨x,hx,rfl⟩
    exact F.map_source (hKF hx)
  obtain ⟨Vi,Gi,hVi,hKVi,hViF,hViClosure,hVib,hGi,hGiF⟩ :=
    exists_actual_global_smooth_map_near_compact F.target F.open_target F.symm hFi
      (F '' K) hImage hImageTarget
  let S := V∩(F.source∩F ⁻¹' Vi)
  have hS : IsOpen S := hV.inter (F.isOpen_inter_preimage hVi)
  have hSF : S⊆F.source := fun _ hx => hx.2.1
  have hKS : K⊆S := fun x hx => ⟨hKV hx,hKF hx,hKVi (mem_image_of_mem F hx)⟩
  have hGFon : EqOn G F S := hGF.mono inter_subset_left
  have hGiOn : ∀ y∈F '' S,Gi y=F.symm y := by
    rintro y ⟨x,hx,rfl⟩
    exact hGiF hx.2.2
  have hLeft : ∀ x∈S,Gi (G x)=x := by
    intro x hx
    rw [hGFon hx,hGiOn (F x) (mem_image_of_mem F hx),F.left_inv (hSF hx)]
  have hRight : ∀ y∈F '' S,G (Gi y)=y := by
    rintro y ⟨x,hx,rfl⟩
    rw [hGiOn (F x) (mem_image_of_mem F hx),F.left_inv (hSF hx),hGFon hx]
  have hTarget : IsOpen (F '' S) :=
    (F.isOpen_image_iff_of_subset_source hSF).mpr hS
  let E : OpenPartialHomeomorph (X n) (X n) :=
    { toFun := G
      invFun := Gi
      source := S
      target := F '' S
      map_source' := by
        intro x hx
        rw [hGFon hx]
        exact mem_image_of_mem F hx
      map_target' := by
        rintro y ⟨x,hx,rfl⟩
        rw [hGiOn (F x) (mem_image_of_mem F hx),F.left_inv (hSF hx)]
        exact hx
      left_inv' := hLeft
      right_inv' := hRight
      continuousOn_toFun := hG.continuous.continuousOn
      continuousOn_invFun := hGi.continuous.continuousOn
      open_source := hS
      open_target := hTarget }
  have hTb : Bornology.IsBounded (F '' S) := by
    apply ((hVb.isCompact_closure.image hG.continuous).isBounded).subset
    rintro y ⟨x,hx,rfl⟩
    exact ⟨x,subset_closure hx.1,hGFon hx⟩
  have hTF : F '' S⊆F.target := by
    rintro y ⟨x,hx,rfl⟩
    exact F.map_source (hSF hx)
  have hTVi : F '' S⊆Vi := by
    rintro y ⟨x,hx,rfl⟩
    exact hx.2.2
  exact ⟨E,hKS,hSF,hTF,(closure_mono inter_subset_left).trans hVClosure,
    (closure_mono hTVi).trans hViClosure,hVb.subset inter_subset_left,
    hTb,hG,hGi,hGFon,hGiOn⟩

end WeightedCalderon.GreenSource
