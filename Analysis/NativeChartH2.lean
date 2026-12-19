module

public import NativeBoundaryH2
public import ShiftedChartTangentialTrace

/-!
# Actual smooth-datum native state: shifted halfspace H2 and zero traces

The true H1 affine state and its genuine scalar-L2-load weak PDE construct
the datum-subtracted shifted equation, then the actual chart-H2 theorem
constructs the halfspace H2 graph.  Its base is identified with the cutoff
of the ORIGINAL state minus the prescribed smooth datum.  Tangential
weak derivatives have actual zero trace.  No H2 unknown, derivative trace,
pointwise state or boundary-gradient continuity is supplied.
Author: Codex AI.  The actual datum lift/q-pairing
assembly is reused with attribution from NativeBoundaryH2 by Codex AI
Codex AI; the source shift is by this author.  PDEAtlas Team
Apache-2.0 chart/H2 and native trace proofs retain their attribution.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set TopologicalSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem exists_native_chart_H2_of_smooth_Dirichlet_data
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (hΩb : Bornology.IsBounded Ω)
    (a : Fin hΩ.N) (hE : ContDiff ℝ 2 (fun x => hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y => (hΩ.chart a).symm y))
    (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hη : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hηbound : ∀ y ∈ HalfSpace.upper n,|η.toFun y|≤1)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hJ : ContDiff ℝ 1 J)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (μ : ℝ) (hμ : 0 < μ) (hmono : ∀ z w,μ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0)
    (U : WkpSpaceOn n 1 2 Ω)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (f : DerivLp n 2 Ω)
    (hweak : ∀ w : Wkp0SpaceOn n 1 2 Ω,
      Integrable (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x,⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
        ∫ x,f x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∃ W : WkpSpaceOn n 2 2 (HalfSpace.upper n),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule ∧
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          (fun y => η.toFun y*(wkpBaseCoordinateCLM U ((hΩ.chart a).symm y)-f0 ((hΩ.chart a).symm y))) ∧
      ∀ k : Fin n,k ≠ PDE.Common.lastIndex (n := n) →
        partialDerivCLM k W ∈ (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule := by
  obtain ⟨V,F,hV,_,hEquation⟩ := exists_actual_native_smooth_datum_shifted_equation
    hΩ.isOpen hΩb J hJ C hC f0 hf0 G hG U htrace f hweak
  have hgf : ContDiff ℝ 1 (gradient f0) := (Profile.gradient_contDiff f0 hf0).of_le (by simp)
  let q := actualShiftedFluxCoordinate Ω J C hC (gradient f0) hgf.continuous V
  have hq : ∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i => derivCoordCLM i V x)+gradient f0 x)-J (gradient f0 x)=
        WithLp.toLp 2 (fun i => q i x) := by
    have hcoords := ae_all_iff.mpr fun i => actualShiftedFluxCoordinate_ae Ω J C hC (gradient f0) hgf.continuous V i
    filter_upwards [Lp.euclideanTuple_apply_ae (fun i => derivCoordCLM i V),hcoords] with x hx hqx
    have hdx : Lp.euclideanTuple (fun i => derivCoordCLM i V) x=WithLp.toLp 2 (fun i => derivCoordCLM i V x) :=
      PiLp.ext fun i => hx i
    rw [← hdx]
    exact PiLp.ext fun i => (hqx i).symm
  have heq := actualShiftedFluxCoordinate_equation_of_integral Ω J C hC (gradient f0) hgf.continuous V F
    (fun w => (hEquation w).2)
  obtain ⟨M,_,hchart⟩ := exists_shifted_chart_H2_with_actual_tangential_zero_trace
    hΩ a hE hSymm J (gradient f0) (hJ.differentiable (by simp)) hgf C L hC hL μ hμ hmono η hη hηbound
  obtain ⟨W,hWtrace,hWbase,hWtan,_⟩ := hchart V q F hq heq
  have hbaseV : (wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => wkpBaseCoordinateCLM U x-f0 x := by
    rw [hV,map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM G),hG] with x hx hgx
    simpa only [Pi.sub_apply,hgx] using hx
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hsource : E.source ⊆ Ω := fun _ hx => hx.2
  have hlocal : ∀ᵐ y ∂domainMeasure n E.target,
      wkpBaseCoordinateCLM (V : WkpSpaceOn n 1 2 Ω) (E.symm y)=
        wkpBaseCoordinateCLM U (E.symm y)-f0 (E.symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (hΩ.chart_symm_contDiff a) (hΩ.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hsource hbaseV)
  have hlocalImp := (ae_restrict_iff' E.open_target.measurableSet).mp hlocal
  refine ⟨W,hWtrace,?_,hWtan⟩
  filter_upwards [hWbase,ae_restrict_of_ae hlocalImp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hw hv hy
  change wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y=_
  have hw' : wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) y=
      η.toFun y*baseCoordCLM V ((hΩ.chart a).symm y) := hw
  rw [hw']
  by_cases hηzero : η.toFun y=0
  · simp only [hηzero,zero_mul]
  · have hyE : y ∈ E.target := by
      rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
      exact ⟨hη (subset_tsupport η.toFun hηzero),hy⟩
    exact congrArg (fun z : ℝ => η.toFun y*z) (hv hyE)

end WeightedCalderon.Extension
