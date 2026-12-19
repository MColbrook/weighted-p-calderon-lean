module

public import ChartH1CorePullback
public import PDE.Spaces.Sobolev.Extension.C1.Assembly.BoundaryPiece.Agreement
public import PDE.Spaces.Sobolev.Extension.C1.Assembly.BoundaryPiece.Coordinates

/-!
# Actual compact multiplier for every native atlas flatten

The genuine atlas flatten agrees with the actual physical field times a
smooth compact multiplier in the SAME selected chart. Its topological
support is contained in the actual transported partition support, where
the canonical target cutoff is one. No positivity of the atlas partition
is assumed. No arbitrary smaller local chart window is identified with a
full atlas piece. Reuse PDEAtlas Team Apache-2.0 actual native flatten,
coordinate support and restricted C1 change-of-variables constructions.
New proof assembly: Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open SobolevSpace.Extension.C1.BoundaryPiece
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 def actualAtlasFlattenMultiplier {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (hei : ContDiff ℝ ∞ (A.chart a).symm) :
    _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  let η := targetSupportCutoff (n := n) (Ω := Ω) a
  exact ⟨fun y => η.toFun y*(A.boundaryCutoff a).toFun ((A.chart a).symm y),
    η.contDiff.mul ((A.boundaryCutoff a).contDiff.comp hei),
    η.hasCompactSupport.mul_right,subset_univ _⟩

 theorem actualAtlasFlattenMultiplier_support {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (hei : ContDiff ℝ ∞ (A.chart a).symm) :
    tsupport (actualAtlasFlattenMultiplier A a hei).toFun ⊆
      @boundarySupportInTarget n inferInstance Ω A a := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  change closure (Function.support (actualAtlasFlattenMultiplier A a hei).toFun) ⊆ _
  apply closure_minimal
  · intro y hy
    change (targetSupportCutoff (n := n) (Ω := Ω) a).toFun y*
      (A.boundaryCutoff a).toFun ((A.chart a).symm y) ≠ 0 at hy
    have hη : (targetSupportCutoff (n := n) (Ω := Ω) a).toFun y ≠ 0 := by
      intro hz
      exact hy (by rw [hz,zero_mul])
    have hβ : (A.boundaryCutoff a).toFun ((A.chart a).symm y) ≠ 0 := by
      intro hz
      exact hy (by rw [hz,mul_zero])
    have hyt : y ∈ (A.chart a).target :=
      tsupport_targetSupportCutoff_subset_target a (subset_tsupport _ hη)
    exact ⟨(A.chart a).symm y,subset_tsupport _ hβ,(A.chart a).right_inv hyt⟩
  · exact (isCompact_boundarySupportInTarget (n := n) (Ω := Ω) a).isClosed

 theorem actual_flatten_base_multiplier_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (hei : ContDiff ℝ ∞ (A.chart a).symm) (U : WkpSpaceOn n 1 2 Ω) :
    baseRepresentative (@flattenCLM n (2 : ENNReal) Ω inferInstance inferInstance A a U)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => (actualAtlasFlattenMultiplier A a hei).toFun y*
          baseRepresentative U ((A.chart a).symm y) := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hs : E.source ⊆ Ω := fun _ hx => hx.2
  have hcut : (fun y => baseRepresentative (cutoffCLM (A.boundaryCutoff a) U) ((A.chart a).symm y))
      =ᵐ[domainMeasure n E.target]
        fun y => (A.boundaryCutoff a).toFun ((A.chart a).symm y)*baseRepresentative U ((A.chart a).symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hs (cutoffCLM_base_apply_ae (A.boundaryCutoff a) U))
  have heq : baseRepresentative (@flattenCLM n (2 : ENNReal) Ω inferInstance inferInstance A a U)
      =ᵐ[domainMeasure n E.target]
        fun y => (A.boundaryCutoff a).toFun ((A.chart a).symm y)*baseRepresentative U ((A.chart a).symm y) :=
    Filter.EventuallyEq.trans (flattenCLM_base_agree_ae (p := (2 : ENNReal)) a U) hcut
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp heq
  filter_upwards [ae_restrict_of_ae himp,
    flattenCLM_base_boundarySupportInTarget_indicator_ae (p := (2 : ENNReal)) a U,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hy hsupport hyupper
  by_cases hyK : y ∈ boundarySupportInTarget (n := n) (Ω := Ω) a
  · have hyE : y ∈ E.target := by
      rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
      exact ⟨boundarySupportInTarget_subset_target a hyK,hyupper⟩
    rw [hy hyE]
    change (A.boundaryCutoff a).toFun ((A.chart a).symm y)*baseRepresentative U ((A.chart a).symm y)=
      ((targetSupportCutoff (n := n) (Ω := Ω) a).toFun y*
        (A.boundaryCutoff a).toFun ((A.chart a).symm y))*baseRepresentative U ((A.chart a).symm y)
    rw [targetSupportCutoff_eq_one_on_boundarySupportInTarget a y hyK,one_mul]
  · have hψzero : (actualAtlasFlattenMultiplier A a hei).toFun y=0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hyK (actualAtlasFlattenMultiplier_support A a hei h))
    rw [← hsupport,indicator_of_notMem hyK,hψzero,zero_mul]

 theorem actual_flatten_eq_cutoff_of_core_representation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (U : WkpSpaceOn n 1 2 Ω) (R : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hR : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      y ∈ @boundarySupportInTarget n inferInstance Ω A a →
        baseRepresentative R y=baseRepresentative U ((A.chart a).symm y)) :
    @flattenCLM n (2 : ENNReal) Ω inferInstance inferInstance A a U=cutoffCLM (actualAtlasFlattenMultiplier A a hei) R := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper n)
  apply Lp.ext
  filter_upwards [actual_flatten_base_multiplier_ae A a hei U,
    cutoffCLM_base_apply_ae (actualAtlasFlattenMultiplier A a hei) R,hR] with y hf hc hr
  change baseRepresentative (@flattenCLM n (2 : ENNReal) Ω inferInstance inferInstance A a U) y=
    baseRepresentative (cutoffCLM (actualAtlasFlattenMultiplier A a hei) R) y
  change baseRepresentative (cutoffCLM (actualAtlasFlattenMultiplier A a hei) R) y=
    (actualAtlasFlattenMultiplier A a hei).toFun y*baseRepresentative R y at hc
  rw [hf,hc]
  by_cases hψ : (actualAtlasFlattenMultiplier A a hei).toFun y=0
  · rw [hψ,zero_mul,zero_mul]
  · rw [hr (actualAtlasFlattenMultiplier_support A a hei (subset_tsupport _ hψ))]

end WeightedCalderon.CriticalRegularity
