module

public import ChartH1ComponentGradient
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.Gradient

/-!
# Physical weak gradients reconstructed from actual H1 component pullbacks

The genuine H1 weak chain rule on the restricted chart applies even when
the physical component has nonzero trace. The true inverse derivative
identity then reconstructs its physical weak gradient on the cutoff core.
No physical gradient equality, derivative representative or C0 premise is
supplied. Author: Codex AI; reuse PDEAtlas Team
Apache-2.0 actual chart inverse/adjoint cancellation and bounded pullback.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_chartGradientMap_H1_component_ae_on_core {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (ξ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (u : WkpSpaceOn n 1 2 Ω) (Z : WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hZ : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun y => ξ.toFun y*wkpBaseCoordinateCLM u ((A.chart a).symm y))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcore : ∀ y ∈ K,ξ.toFun =ᶠ[nhds y] 1) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ (A.chart a).target → y ∈ K →
      chartGradientMap (A.chart a) y (wkpGradientCLM Z y)=
        WithLp.toLp 2 (fun j => u.val (singleDerivIndex n j) ((A.chart a).symm y)) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have htarget : E.target ⊆ HalfSpace.upper n :=
    SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_subset_upper a
  have hsource : E.source ⊆ Ω := fun _ hx => hx.2
  have hEtBounded : Bornology.IsBounded E.target :=
    (A.chart_target_bounded a).subset (fun _ hx => hx.1)
  have hEsBounded : Bornology.IsBounded E.source :=
    isBounded_source_of_isBounded_target (A.chart_symm_contDiff a).continuous hEtBounded
  have hd := actual_H1_localized_inverse_chainRule E.symm
    (A.chart_symm_contDiff a) (A.chart_contDiff a) hEsBounded htarget hsource ξ u Z hZ hcore
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hd
  filter_upwards [ae_restrict_of_ae himp,wkpGradientCLM_apply_ae Z,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hy hgrad hyupper hyT hyK
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hyT,hyupper⟩
  apply chartGradientMap_of_inverse_chainRule (A.chart a) (A.chart_contDiff a)
    (A.chart_symm_contDiff a) hyT
  intro j
  rw [hgrad j]
  exact hy hyE hyK j

end WeightedCalderon.CriticalRegularity
