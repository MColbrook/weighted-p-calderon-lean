module
public import PhysicalChartTestExtension

/-! Genuine compact ambient complex finite-layer tests, including the
physical boundary. True profile support is transported through the actual
signed linear coordinates and local physical chart, then extended by zero.
All ambient smoothness/compactness and the exact boundary phase/amplitude
are proved, independently of M. No native DirichletData or supplied smooth
extension/trace certificate. New Codex AI assembly;
pinned attributed OpenAICalderon profile support/face proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_signed_finiteWave_tsupport_subset
    {U : Set (Space m)} (hU : IsOpen U) {ξ : Fin m → ℝ}
    (B : BoundaryLayerCoefficients ξ U) {K : Set (Space m)} (hK : IsCompact K)
    (a : Space m → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y∉K,a y=0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) :
    tsupport (B.finiteWave a η M h ∘ signedLayerCoordinates.symm) ⊆
      signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut) := by
  apply closure_minimal ?_ ((hK.prod isCompact_Icc).image signedLayerCoordinates.continuous).isClosed
  intro z hz
  have hzV : signedLayerCoordinates.symm z ∈ tsupport (B.finiteWave a η M h) :=
    subset_tsupport _ hz
  have hs := B.finiteWave_tsupport_subset hU hK.isClosed a ha ha0 η M h hzV
  refine ⟨signedLayerCoordinates.symm z,⟨hs.1,?_⟩,signedLayerCoordinates.apply_symm_apply z⟩
  have ht := hs.2
  rw [η.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero] at ht
  exact abs_le.mp ht

theorem exists_physical_finite_layer_test
    {U : Set (Space m)} (hU : IsOpen U) {ξ : Fin m → ℝ}
    (B : BoundaryLayerCoefficients ξ U) {K : Set (Space m)} (hK : IsCompact K) (hKU : K⊆U)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (a : Space m → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y∉K,a y=0)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' Ψ.source)
    (M : ℕ) (h : ℝ) :
    ∃ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
      φ.toFun=physicalChartZeroExtension Ψ (B.finiteWave a η M h ∘ signedLayerCoordinates.symm) ∧
      tsupport φ.toFun ⊆ Ψ '' (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) ∧
      (∀ z∈Ψ.source,φ.toFun (Ψ z)=B.finiteWave a η M h (signedLayerCoordinates.symm z)) ∧
      ∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ.source →
        φ.toFun (Ψ (signedLayerCoordinates (y,0)))=tangentialWave ξ h y*a y := by
  let v := B.finiteWave a η M h ∘ signedLayerCoordinates.symm
  let L := signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)
  have hv : ContDiff ℝ ∞ v :=
    (B.finiteWave_contDiff hU hK.isClosed hKU a ha ha0 η η.contDiff M h).comp signedLayerCoordinates.symm.contDiff
  have hL : IsCompact L := (hK.prod isCompact_Icc).image signedLayerCoordinates.continuous
  have hLO : L⊆Ψ.source := by
    rintro z ⟨w,hw,rfl⟩
    exact hTube hw
  have hsupp := physical_signed_finiteWave_tsupport_subset hU B hK a ha ha0 η M h
  have hv0 : ∀ z∉L,v z=0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hvz => hz (hsupp hvz))
  have hExt := physicalChartZeroExtension_smooth_compact Ψ hΨi v hv L hL hLO hv0
  let φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ) :=
    ⟨physicalChartZeroExtension Ψ v,hExt.1,hExt.2.1,subset_univ _⟩
  refine ⟨φ,rfl,hExt.2.2,?_,?_⟩
  · intro z hz
    exact physicalChartZeroExtension_on_chart Ψ v hz
  · intro y hy
    change physicalChartZeroExtension Ψ v (Ψ (signedLayerCoordinates (y,0)))=_
    rw [physicalChartZeroExtension_on_chart Ψ v hy]
    change B.finiteWave a η M h (signedLayerCoordinates.symm (signedLayerCoordinates (y,0)))=_
    rw [signedLayerCoordinates.symm_apply_apply]
    exact B.finiteWave_face a η (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)) M h y

end WeightedCalderon.GreenSource
