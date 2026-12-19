module
public import ParametricPhysicalMetricTrial

/-! The true physical side of a signed normal chart controls the whole closure
and the actual compact physical trial support. Thus every physical forcing
point in the real domain maps into one compact inward tube whose normal
segments remain in the metric room. No halfspace/closure certificate is input.
Codex AI; Mathlib closure and local chart continuity
are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physicalChart_normal_nonnegative_on_closure
    (Ω : Set (X (n+1)))
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    {x : X (n+1)} (hxT : x∈Ψ.target) (hx : x∈closure Ω) :
    0 ≤ Ψ.symm x 0 := by
  by_contra h
  have hn : Ψ.symm x 0<0 := lt_of_not_ge h
  have hCont : ContinuousAt (fun y => Ψ.symm y 0) x :=
    (EuclideanSpace.proj (0 : Fin (n+1))).continuous.continuousAt.comp
      (Ψ.continuousOn_symm.continuousAt (Ψ.open_target.mem_nhds hxT))
  have hNeg : {y | Ψ.symm y 0<0}∈nhds x :=
    hCont.preimage_mem_nhds (isOpen_Iio.mem_nhds hn)
  obtain ⟨y,hy⟩ := mem_closure_iff_nhds.mp hx
    (Ψ.target ∩ {y | Ψ.symm y 0<0})
    (inter_mem (Ψ.open_target.mem_nhds hxT) hNeg)
  have hyT := hy.1.1
  have hyΩ : Ψ (Ψ.symm y)∈Ω := by
    simpa only [Ψ.right_inv hyT] using hy.2
  have hp := (hSide (Ψ.symm y) (Ψ.map_target hyT)).mp hyΩ
  exact (not_lt_of_ge hp.le) hy.1.2

theorem physical_compact_tube_preimage_inward
    (Ω : Set (X (n+1)))
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hSide : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0<z 0)
    {K : Set (X n)} (hK : IsCompact K)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source) :
    let L := signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)
    IsCompact (Ψ '' L ∩ closure Ω) ∧
    (Ψ '' L ∩ closure Ω) ⊆ Ψ.target ∧
    ∀ x∈Ψ '' L ∩ closure Ω,
      signedLayerCoordinates.symm (Ψ.symm x)∈K ×ˢ Icc (0 : ℝ) η.rOut := by
  let L := signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)
  have hL : IsCompact L := (hK.prod isCompact_Icc).image signedLayerCoordinates.continuous
  have hLO : L⊆Ψ.source := by
    rintro z ⟨w,hw,rfl⟩
    exact hTube hw
  have hPhys : IsCompact (Ψ '' L) := hL.image_of_continuousOn (Ψ.continuousOn.mono hLO)
  have hT : Ψ '' L⊆Ψ.target := by
    rintro x ⟨z,hz,rfl⟩
    exact Ψ.map_source (hLO hz)
  refine ⟨hPhys.inter_right isClosed_closure,inter_subset_left.trans hT,?_⟩
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hx.1
  obtain ⟨w,hw,hwz⟩ := hz
  have hzS : z∈Ψ.source := hLO ⟨w,hw,hwz⟩
  have hInv : Ψ.symm x=z := by rw [←hzx,Ψ.left_inv hzS]
  have hSigned : signedLayerCoordinates.symm (Ψ.symm x)=w := by
    rw [hInv,←hwz,signedLayerCoordinates.symm_apply_apply]
  rw [hSigned]
  refine ⟨hw.1,?_,hw.2.2⟩
  have hn := physicalChart_normal_nonnegative_on_closure Ω Ψ hSide (hT hx.1) hx.2
  rw [hInv,←hwz,signedLayerCoordinates_height] at hn
  exact hn

theorem signed_inward_segment_mem_tube
    {K : Set (X n)} (η : ContDiffBump (0 : ℝ))
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
    {y : X n} (hy : y∈K) {t : ℝ} (ht : t∈Icc (0 : ℝ) η.rOut)
    {s : ℝ} (hs : s∈Icc (0 : ℝ) 1) :
    signedLayerCoordinates (y,s*t)∈Ψ.source := by
  apply hTube
  refine ⟨hy,?_,?_⟩
  · exact (neg_nonpos.mpr η.rOut_pos.le).trans (mul_nonneg hs.1 ht.1)
  · exact (mul_le_of_le_one_left ht.1 hs.2).trans ht.2

end WeightedCalderon.GreenSource
