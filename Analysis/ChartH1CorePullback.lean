module

public import ChartH1ComponentGradient
public import SourceExtension
public import PDE.Spaces.Sobolev.Extension.C1.Assembly.Operator
public import PDE.Spaces.Sobolev.Localization.Cutoff.HigherOrderExtension

/-!
# Actual compact-core H1 pullbacks for arbitrary physical components

A genuine C1-domain extension, full-chart bounded H1 pullback and actual
smooth cutoff extension construct the upper-halfspace H1 graph. On any
given compact chart core its base is the physical component composed with
the inverse chart. No zero trace, gradient continuity, pullback graph or
representative certificate is assumed. The compactly localized version
is literally a true cutoff of a genuine H1 state, so its native trace has
the actual cutoff-product identity used in finite-window gluing.
Author: Codex AI; reuse PDEAtlas Team Apache-2.0
actual C1 extension/reflection, bounded H1 change of variables, restriction
and cutoff extension; actual smooth compact separation from SourceExtension.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_H1_chart_core_pullback {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hKt : K ⊆ (A.chart a).target) (u : WkpSpaceOn n 1 2 Ω) :
    ∃ V : WkpSpaceOn n 1 2 (HalfSpace.upper n),
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ K →
        baseRepresentative V y=baseRepresentative u ((A.chart a).symm y) := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := A
  obtain ⟨κ0,O,hκ0,hκc,hκt,hO,hKO,hOt,hκone,hκrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K (A.chart a).target hK
      (A.chart a).open_target hKt
  let κ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    ⟨κ0,hκ0,hκc,subset_univ _⟩
  have hκtarget : tsupport κ.toFun ⊆ (A.chart a).target := hκt
  let Ue := SobolevSpace.Extension.C1.extensionCLM (p := (2 : ENNReal)) u
  let w := restrictCLM (A.chart a).open_source.measurableSet (subset_univ (A.chart a).source) Ue
  have hsourceBounded : Bornology.IsBounded (A.chart a).source :=
    isBounded_source_of_isBounded_target (A.chart_symm_contDiff a).continuous (A.chart_target_bounded a)
  let P := boundedW1pPullbackCLM (p := (2 : ENNReal))
    (A.chart_symm_contDiff a) (A.chart_contDiff a) hsourceBounded w
  have hPwhole : baseRepresentative P =ᵐ[domainMeasure n (A.chart a).target]
      fun y => baseRepresentative Ue ((A.chart a).symm y) := by
    have hb := boundedW1pPullbackCLM_base_ae (p := (2 : ENNReal))
      (A.chart_symm_contDiff a) (A.chart_contDiff a) hsourceBounded w
    have hr := (quasiMeasurePreserving_partialHomeomorph (E := (A.chart a).symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (restrictCLM_apply_ae (A.chart a).open_source.measurableSet
          (subset_univ (A.chart a).source) Ue (baseIndex n 1))
    exact hb.trans hr
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hs : E.source ⊆ Ω := fun _ hx => hx.2
  have ht : E.target ⊆ (A.chart a).target := fun _ hx => hx.1
  have hUactual : (fun y => baseRepresentative Ue (E.symm y)) =ᵐ[domainMeasure n E.target]
      fun y => baseRepresentative u (E.symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hs (SobolevSpace.Extension.C1.extensionCLM_agree_ae u))
  have hPactual : baseRepresentative P =ᵐ[domainMeasure n E.target]
      fun y => baseRepresentative u ((A.chart a).symm y) :=
    by
      have hPsmall : baseRepresentative P =ᵐ[domainMeasure n E.target]
          fun y => baseRepresentative Ue ((A.chart a).symm y) :=
        ae_restrict_of_ae_restrict_of_subset ht hPwhole
      exact hPsmall.trans hUactual
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hPactual
  let G := extendByCutoff (n := n) (k := 1) (p := (2 : ENNReal))
    (A.chart a).open_target (subset_univ (A.chart a).target) κ hκtarget P
  let V := restrictCLM (HalfSpace.measurableSet_upper n) (subset_univ (HalfSpace.upper n)) G
  have hG : baseRepresentative G =ᵐ[volume] fun y => κ.toFun y*baseRepresentative P y := by
    simpa only [domainMeasure,Measure.restrict_univ] using extendByCutoff_base_ae
      (n := n) (k := 1) (p := (2 : ENNReal)) (A.chart a).open_target
      (subset_univ (A.chart a).target) κ hκtarget P
  refine ⟨V,?_⟩
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper n)
      (subset_univ (HalfSpace.upper n)) G (baseIndex n 1),
    ae_restrict_of_ae hG,ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hv hg hp hyupper hyK
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hKt hyK,hyupper⟩
  have hvalue : κ.toFun y=1 := hκone (hKO hyK)
  change baseRepresentative V y=baseRepresentative G y at hv
  rw [hv,hg,hvalue,one_mul]
  exact hp hyE

 theorem exists_actual_compact_H1_chart_pullback {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hθ : tsupport θ.toFun ⊆ (A.chart a).target) (u : WkpSpaceOn n 1 2 Ω) :
    ∃ V : WkpSpaceOn n 1 2 (HalfSpace.upper n),
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport θ.toFun →
        baseRepresentative V y=baseRepresentative u ((A.chart a).symm y)) ∧
      (baseRepresentative (cutoffCLM θ V) =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => θ.toFun y*baseRepresentative u ((A.chart a).symm y)) := by
  obtain ⟨V,hV⟩ := exists_actual_H1_chart_core_pullback A a (tsupport θ.toFun) θ.hasCompactSupport hθ u
  refine ⟨V,hV,?_⟩
  filter_upwards [cutoffCLM_base_apply_ae θ V,hV] with y hc hv
  change baseRepresentative (cutoffCLM θ V) y=θ.toFun y*baseRepresentative V y at hc
  rw [hc]
  by_cases hzero : θ.toFun y=0
  · simp only [hzero,zero_mul]
  · rw [hv (subset_tsupport θ.toFun hzero)]

end WeightedCalderon.CriticalRegularity
