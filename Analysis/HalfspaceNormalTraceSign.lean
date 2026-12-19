module
public import GlobalNormalTraceSign
public import HalfspaceHilbertZeroTrace
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.OddSecondOrder
public import PDE.Spaces.Sobolev.GraphSpace.Operators.OrderRestriction

/-! True normal derivative trace order from weak value barriers.
The actual zero-trace H2 state is extended by the proved odd H2 operator.
No derivative trace condition is required for that extension. Genuine
restriction commutes with lower-order and derivative graph rows, so the
inward H1 quotient/trace limit proves its actual normal derivative trace
is nonnegative whenever its original value is nonnegative AE.
Applying this to a difference gives normal trace comparison for actual
H2 barriers with the same closure-defined affine trace. No continuous
unknown/gradient, pointwise boundary slice or normal-trace certificate is
assumed. This is the Sobolev trace-transfer step; construction of original
PDE barriers and any uniform constants remain separate.
Reuse: PDEAtlas Team Apache-2.0 actual odd H2 extension and graph restriction,
immutable 5667695a5658fd715b2b0066e961f33fe056b258. New assembly: Codex AI.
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

 theorem halfspace_H2_normal_trace_nonneg {m : ℕ}
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (hW : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      0 ≤ wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) :
    0 ≤ trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W) := by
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
      0 ≤ wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x := by
    filter_upwards [hb,hW] with x hx hw
    exact hw.trans_eq hx
  have hz : trace m (R (lowerOrderCLM (by omega : 1 ≤ 2) G))=0 := by
    rw [hRlower]
    exact halfspace_Hilbert_trace_eq_zero_of_mem_H10 _ htrace
  have hpos := global_H2_normal_trace_nonneg_of_zero_trace_nonneg G hn hz
  rw [hD] at hpos
  exact hpos

 theorem halfspace_H2_normal_trace_nonneg_ae {m : ℕ}
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (hW : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      0 ≤ wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      0 ≤ trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W) y :=
  (Lp.coeFn_nonneg _).mpr (halfspace_H2_normal_trace_nonneg W htrace hW)

 theorem halfspace_H2_normal_trace_le_of_ae_le_same_trace {m : ℕ}
    (U V : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) (V-U) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (hUV : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) U) x ≤
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) V) x) :
    trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) U) ≤
      trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) V) := by
  have hn : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      0 ≤ wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) (V-U)) x := by
    rw [map_sub,map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) V))
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) U)),hUV] with x hx hle
    rw [hx,Pi.sub_apply]
    exact sub_nonneg.mpr hle
  have hz := halfspace_H2_normal_trace_nonneg (V-U) htrace hn
  rw [map_sub,map_sub] at hz
  exact sub_nonneg.mp hz

end WeightedCalderon.Extension
