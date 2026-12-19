module
public import SourceFirstNormalCoordinates
public import Mathlib.Topology.MetricSpace.Thickening

/-! Genuine compact signed collar tubes in the actual physical layer chart.
The width follows from compactness of K times {0} and openness of the chart
source. A true smooth bump is then chosen BEFORE frequency, profile order
or semiclassical scale. No tube-width or cutoff-support certificate is
assumed. New Codex AI proof using the attributed
Mathlib compact-thickening and product-distance theorems. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_physical_signed_layer_compact_tube
    {O : Set (Space (m+1))} (hO : IsOpen O)
    {K : Set (Space m)} (hK : IsCompact K)
    (hFace : ∀ y∈K,signedLayerCoordinates (y,(0 : ℝ))∈O) :
    ∃ δ : ℝ,0<δ ∧ K ×ˢ Icc (-δ) δ ⊆ signedLayerCoordinates ⁻¹' O := by
  have hK0 : IsCompact (K ×ˢ ({0} : Set ℝ)) := hK.prod isCompact_singleton
  have hOpen : IsOpen (signedLayerCoordinates ⁻¹' O) :=
    hO.preimage signedLayerCoordinates.continuous
  have hSub : K ×ˢ ({0} : Set ℝ) ⊆ signedLayerCoordinates ⁻¹' O := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have ht0 : t=0 := ht
    subst t
    exact hFace y hy
  obtain ⟨δ,hδ,hTube⟩ := hK0.exists_cthickening_subset_open hOpen hSub
  refine ⟨δ,hδ,?_⟩
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  apply hTube
  apply Metric.mem_cthickening_of_dist_le (y,t) (y,(0 : ℝ)) δ
    (K ×ˢ ({0} : Set ℝ)) ⟨hy,by simp⟩
  simpa only [dist_prod_same_left,Real.dist_eq,sub_zero] using (abs_le.mpr ht)

theorem exists_physical_signed_layer_collar_bump
    {O : Set (Space (m+1))} (hO : IsOpen O)
    {K : Set (Space m)} (hK : IsCompact K)
    (hFace : ∀ y∈K,signedLayerCoordinates (y,(0 : ℝ))∈O) :
    ∃ η : ContDiffBump (0 : ℝ),
      K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' O ∧
      IsCompact (signedLayerCoordinates '' (K ×ˢ Icc (-η.rOut) η.rOut)) := by
  obtain ⟨δ,hδ,hTube⟩ := exists_physical_signed_layer_compact_tube hO hK hFace
  let η : ContDiffBump (0 : ℝ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  refine ⟨η,?_,(hK.prod isCompact_Icc).image signedLayerCoordinates.continuous⟩
  intro z hz
  apply hTube
  refine ⟨hz.1,?_,?_⟩
  · have h := hz.2.1
    change -(δ/2)≤z.2 at h
    linarith
  · have h := hz.2.2
    change z.2≤δ/2 at h
    linarith

end WeightedCalderon.GreenSource
