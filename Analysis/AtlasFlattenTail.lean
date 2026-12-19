module

public import AtlasFlattenMultiplier
public import HalfspaceCutoffTail
public import PDE.Spaces.Sobolev.Calculus.Composition.DomainLipschitz
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-!
# Genuine upper-tail admissibility of every actual native atlas piece

The physical upper tail is constructed by the actual open-domain Lipschitz
Sobolev chain rule. A genuine inverse-chart representative on the actual
transported atlas support identifies its true flatten with a smooth compact
multiple of the halfspace upper tail. The actual native trace bound makes
the latter cutoff tail H10. No positivity of the original atlas partition,
continuous gradient, supplied flattened graph or admissibility certificate
is assumed. The source must still derive the genuine core representation
and trace bound; SourceUniformChartComponentTrace supplies those inputs.
Reuse PDEAtlas Team Apache-2.0 actual Lipschitz composition, graph uniqueness
and H10 cutoff-density proofs, plus the attributed actual trace-tail proof
of Codex AI. New assembly: Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open SobolevSpace.Extension.C1.BoundaryPiece
open SobolevSpace.WeakChangeOfVariables
open SobolevSpace.Trace.HalfSpace WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 def actualPhysicalUpperTail {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (k : ℝ)
    (U : WkpSpaceOn n 1 2 Ω) : WkpSpaceOn n 1 2 Ω := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  exact lipschitzCompositionOn A.isOpen (upperTailMap_lipschitz k) U

 theorem actualPhysicalUpperTail_base_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (k : ℝ)
    (U : WkpSpaceOn n 1 2 Ω) :
    baseRepresentative (actualPhysicalUpperTail A k U)
      =ᵐ[domainMeasure n Ω] fun x => max (baseRepresentative U x-k) 0 := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  exact lipschitzCompositionOn_base_ae A.isOpen (upperTailMap_lipschitz k) U

 theorem actual_upperTail_chart_core_ae {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (U : WkpSpaceOn (m+1) 1 2 Ω)
    (R : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (hR : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ @boundarySupportInTarget (m+1) inferInstance Ω A a →
        baseRepresentative R y=baseRepresentative U ((A.chart a).symm y)) :
    ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ @boundarySupportInTarget (m+1) inferInstance Ω A a →
        baseRepresentative (halfspaceUpperTailState k hk R) y=
          baseRepresentative (actualPhysicalUpperTail A k U) ((A.chart a).symm y) := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω := A
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hs : E.source ⊆ Ω := fun _ hx => hx.2
  have hcomp : (fun y => baseRepresentative (actualPhysicalUpperTail A k U) ((A.chart a).symm y))
      =ᵐ[domainMeasure (m+1) E.target]
        fun y => max (baseRepresentative U ((A.chart a).symm y)-k) 0 :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hs (actualPhysicalUpperTail_base_ae A k U))
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hcomp
  filter_upwards [hR,halfspaceUpperTailState_base_ae k hk R,ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper (m+1))] with y hr ht hc hyupper hyK
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨boundarySupportInTarget_subset_target a hyK,hyupper⟩
  change baseRepresentative (halfspaceUpperTailState k hk R) y=
    max (baseRepresentative R y-k) 0 at ht
  rw [ht,hr hyK,hc hyE]

 theorem actual_atlas_flatten_upperTail_mem_H10 {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (U : WkpSpaceOn (m+1) 1 2 Ω)
    (R : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (hR : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ @boundarySupportInTarget (m+1) inferInstance Ω A a →
        baseRepresentative R y=baseRepresentative U ((A.chart a).symm y))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m R y ≤ k) :
    @flattenCLM (m+1) (2 : ENNReal) Ω inferInstance inferInstance A a (actualPhysicalUpperTail A k U) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω := A
  let η := targetSupportCutoff (n := m+1) (Ω := Ω) a
  let ψ := actualAtlasFlattenMultiplier A a hei
  let S := halfspaceUpperTailState k hk R
  have hη : ∀ x,0 ≤ η.toFun x := fun x => (targetSupportCutoff_mem_Icc a x).1
  have hmem : cutoffCLM η S ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule :=
    halfspace_cutoff_upperTail_mem_H10 R k hk htrace η hη
  have heq : flattenCLM (p := (2 : ENNReal)) a (actualPhysicalUpperTail A k U)=cutoffCLM ψ S :=
    actual_flatten_eq_cutoff_of_core_representation A a hei (actualPhysicalUpperTail A k U) S
      (actual_upperTail_chart_core_ae A a U R k hk hR)
  have hcut : cutoffCLM ψ S=cutoffCLM ψ (cutoffCLM η S) := by
    apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
    apply Lp.ext
    filter_upwards [cutoffCLM_base_apply_ae ψ S,
      cutoffCLM_base_apply_ae ψ (cutoffCLM η S),cutoffCLM_base_apply_ae η S] with y hl hr hηy
    change baseRepresentative (cutoffCLM ψ S) y=ψ.toFun y*baseRepresentative S y at hl
    change baseRepresentative (cutoffCLM ψ (cutoffCLM η S)) y=
      ψ.toFun y*baseRepresentative (cutoffCLM η S) y at hr
    change baseRepresentative (cutoffCLM η S) y=η.toFun y*baseRepresentative S y at hηy
    change baseRepresentative (cutoffCLM ψ S) y=baseRepresentative (cutoffCLM ψ (cutoffCLM η S)) y
    rw [hl,hr,hηy]
    by_cases hz : ψ.toFun y=0
    · rw [hz,zero_mul,zero_mul]
    · have hK : y ∈ boundarySupportInTarget (n := m+1) (Ω := Ω) a :=
        actualAtlasFlattenMultiplier_support A a hei (subset_tsupport _ hz)
      have hηone : η.toFun y=1 := targetSupportCutoff_eq_one_on_boundarySupportInTarget a y hK
      rw [hηone,one_mul]
  rw [heq,hcut]
  exact cutoffCLM_mem_H10_of_mem_H10 (HalfSpace.isOpen_upper (m+1)) ψ ⟨cutoffCLM η S,hmem⟩

end WeightedCalderon.CriticalRegularity
