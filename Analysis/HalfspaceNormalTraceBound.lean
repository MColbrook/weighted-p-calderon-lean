module
public import GlobalNormalTraceBound
public import HalfspaceNormalTraceSign

/-! True linear height size gives the genuine halfspace normal trace cap.
The actual zero-trace H2 state's odd global H2 extension is constructed
internally. Real restriction identities transport its displayed AE height
bound. True translated trace estimates and H1/Lp limits yield the actual
native Hilbert trace bound for its INWARD normal weak derivative.
No continuous state/gradient, compact majorant, supplied normal trace or
global extension is assumed. The actual H2/zero trace/height size remain
inputs to be derived from the genuine capped PDE and barriers separately.
Reuse: attributed PDEAtlas Team Apache-2.0 odd H2 extension/restriction,
immutable 5667695a5658fd715b2b0066e961f33fe056b258, and the author's checked
trace/quotient/AE-limit assemblies. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.HigherOrderReflection
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal RealInnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem halfspace_H2_normal_trace_abs_le_of_height_bound {m : ℕ}
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x|≤C*x (Fin.last m)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      |trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W) y|≤C := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let W0 : OddReflectionH2Space (m+1) := ⟨W,htrace⟩
  let G := oddReflectionH2 (n := m+1) W0
  let R : WkpSpaceOn (m+1) 1 2 univ →L[ℝ] WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
    restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
  have hRG : restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1))) G=W :=
    restrict_oddReflectionH2 (n := m+1) W0
  have hRlower : R (lowerOrderCLM (by omega : 1 ≤ 2) G)=lowerOrderCLM (by omega : 1 ≤ 2) W := by
    change restrictCLM _ _ (lowerOrderCLM _ G)=_
    rw [restrictCLM_lowerOrderCLM_apply,hRG]
  have hD : R (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) G)=
      partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W := by
    have hc : R (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) G)=
        partialDerivCLM (PDE.Common.lastIndex (n := m+1))
          (restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1))) G) := by
      apply Subtype.ext
      apply PiLp.ext
      intro q
      simp only [R,restrictCLM_apply_coe,restrictAmbient_apply,partialDerivCLM,derivativeWordCLM_apply]
    exact hc.trans (congrArg (partialDerivCLM (PDE.Common.lastIndex (n := m+1))) hRG)
  have hb : (wkpBaseCoordinateCLM (R (lowerOrderCLM (by omega : 1 ≤ 2) G)) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) := by
    simpa only [wkpBaseCoordinateCLM_apply] using restrictCLM_apply_ae
      (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
      (lowerOrderCLM (by omega : 1 ≤ 2) G) (baseIndex (m+1) 1)
  rw [hRlower] at hb
  have hn : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x|≤C*x (Fin.last m) := by
    filter_upwards [hb,hW] with x hx hw
    rw [← hx]
    exact hw
  have hz : trace m (R (lowerOrderCLM (by omega : 1 ≤ 2) G))=0 := by
    rw [hRlower]
    exact halfspace_Hilbert_trace_eq_zero_of_mem_H10 _ htrace
  have hpos := global_H2_normal_trace_abs_le_of_height_bound G hC hn hz
  rw [hD] at hpos
  exact hpos


end WeightedCalderon.Extension
