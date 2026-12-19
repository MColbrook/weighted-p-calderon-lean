module
public import HalfspaceHilbertTraceBounds
public import HalfspaceHilbertZeroTrace
public import ShiftedChartTangentialTrace
public import NativeSmoothDatumShift
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.Operator

/-! True local bulk component amplitude bounds the smooth tangential
datum derivative at a flat boundary center. Only the unknown's actual
H2 graph and genuine zero trace are used, not gradient continuity.
A real compact cutoff localizes the bulk bound. Its completed trace is
bounded by actual height-average order, while genuine tangential H10
and the smooth-core trace law identify that trace with the datum.
New proof assembly: Codex AI. Reuses the attributed
PDEAtlas actual tangential difference quotient/trace proofs and actual
native trace-order and weak/classical datum identities. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 theorem halfspace_tangential_datum_center_abs_le_of_local_component_bound
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (i : Fin (m+1)) (hi : i ≠ PDE.Common.lastIndex (n := m+1))
    (E : Set (EuclideanSpace ℝ (Fin (m+1))))
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hθE : tsupport θ.toFun ⊆ E) (hθ : ∀ x,0 ≤ θ.toFun x ∧ θ.toFun x ≤ 1)
    (P : EuclideanSpace ℝ (Fin m)) (hθP : θ.toFun (joinTangentialNormal (P,0))=1)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E →
      |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤μ) :
    |PDE.partialDeriv i f (joinTangentialNormal (P,0))|≤μ := by
  let X := partialDerivCLM i (W+H)
  let Z := cutoffCLM θ X
  have hZcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM Z x|≤μ := by
    filter_upwards [cutoffCLM_base_apply_ae θ X,hcap] with x hx hcx
    change wkpBaseCoordinateCLM Z x=θ.toFun x*wkpBaseCoordinateCLM X x at hx
    rw [hx,abs_mul]
    by_cases hs : x ∈ tsupport θ.toFun
    · have hθabs : |θ.toFun x|≤1 := (abs_of_nonneg (hθ x).1).trans_le (hθ x).2
      calc
        _ ≤ 1*μ := mul_le_mul hθabs (hcx (hθE hs)) (abs_nonneg _) (by norm_num)
        _ = μ := one_mul μ
    · rw [image_eq_zero_of_notMem_tsupport hs,abs_zero,zero_mul]
      exact hμ
  have htcap := halfspace_Hilbert_trace_abs_le_of_height_bound Z (C := 0) (D := μ)
    (by norm_num) (by simpa using hZcap)
  have hWi := halfspace_H2_tangential_partial_mem_H10 W hW i hi
  let U0 : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    cutoffH10 (HalfSpace.isOpen_upper (m+1)) θ ⟨partialDerivCLM i W,hWi⟩
  have hzero : trace m U0.val=0 := halfspace_Hilbert_trace_H10_eq_zero U0
  have hdecomp : Z=U0.val+cutoffCLM θ (partialDerivCLM i H) := by
    simp only [Z,X,map_add,U0,cutoffH10_apply_coe]
  have hFi : ContDiff ℝ ∞ (PDE.partialDeriv i f) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf [i]
  have hHi : (wkpBaseCoordinateCLM (partialDerivCLM i H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn (HalfSpace.isOpen_upper (m+1))
      (lowerOrderCLM (by omega : 1 ≤ 2) H) ((hf.of_le (by simp)).contDiffOn) hH i
  let τ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤ :=
    ⟨fun x => θ.toFun x*PDE.partialDeriv i f x,θ.contDiff.mul hFi,
      θ.hasCompactSupport.mul_right,subset_univ _⟩
  let τG : GlobalTestFunction m := ⟨τ,subset_univ _⟩
  have hτbase : (wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m τG) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] τ.toFun := by
    rw [globalTestFunctionToUpperH1Linear_eq_mk]
    simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal))
        (Ω := HalfSpace.upper (m+1)) τ.toFun τ.contDiff τ.hasCompactSupport (baseIndex (m+1) 1)
  have hτEq : cutoffCLM θ (partialDerivCLM i H)=globalTestFunctionToUpperH1Linear m τG := by
    apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
    apply Lp.ext
    filter_upwards [cutoffCLM_base_apply_ae θ (partialDerivCLM i H),hHi,hτbase] with x hx hix hτx
    change wkpBaseCoordinateCLM (cutoffCLM θ (partialDerivCLM i H)) x=
      wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m τG) x
    exact hx.trans ((congrArg (fun t : ℝ => θ.toFun x*t) hix).trans hτx.symm)
  have htrace : trace m Z=globalTestFunctionBoundaryLinear m τG := by
    rw [hdecomp,map_add,hzero,zero_add,hτEq,trace_smooth]
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      |θ.toFun (joinTangentialNormal (y,0))*PDE.partialDeriv i f (joinTangentialNormal (y,0))|≤μ := by
    rw [htrace] at htcap
    filter_upwards [htcap,globalTestFunctionBoundaryLinear_apply_ae m τG] with y hy hty
    change globalTestFunctionBoundaryLinear m τG y=
      θ.toFun (joinTangentialNormal (y,0))*PDE.partialDeriv i f (joinTangentialNormal (y,0)) at hty
    rw [hty] at hy
    exact hy
  have hface : Continuous (fun y : EuclideanSpace ℝ (Fin m) => joinTangentialNormal (y,0)) :=
    tangentialNormalContinuousLinearEquiv.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
      θ.toFun (joinTangentialNormal (y,0))*PDE.partialDeriv i f (joinTangentialNormal (y,0))) :=
    (θ.contDiff.continuous.mul hFi.continuous).comp hface
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin m) |
      |θ.toFun (joinTangentialNormal (y,0))*PDE.partialDeriv i f (joinTangentialNormal (y,0))|≤μ} :=
    isClosed_le hc.abs continuous_const
  have hp : |θ.toFun (joinTangentialNormal (P,0))*PDE.partialDeriv i f (joinTangentialNormal (P,0))|≤μ :=
    hclosed.closure_subset_iff.mpr (fun _ hx => hx) ((volume.dense_of_ae hae) P)
  rw [hθP,one_mul] at hp
  exact hp

end WeightedCalderon.CriticalRegularity
