module

public import NativeHalfspaceGreenBound
public import HalfspaceLevelCutoff

/-! The genuine halfspace Green identity for TWO arbitrary native H1 states.
No test has to vanish at the boundary. The completed trace product is
retained with the inward-normal sign. Actual smooth halfspace H1 density
and continuous native L2/trace pairings extend the already proved smooth
test identity. No Green identity, derivative, zero trace or C0 field is
supplied. Reuse attributed pinned native density/trace and exact normal
integration proofs. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_H1_normal_green {m : ℕ}
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U,
      wkpBaseCoordinateCLM V⟫_ℝ+
      ⟪wkpBaseCoordinateCLM U,
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ=
      -⟪trace m U,trace m V⟫_ℝ := by
  let L : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))→L[ℝ]ℝ :=
    (innerSL ℝ (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U)).comp
      wkpBaseCoordinateCLM+
      (innerSL ℝ (wkpBaseCoordinateCLM U)).comp
        (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)))+
      (innerSL ℝ (trace m U)).comp (trace m)
  have heval (W : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
      L W=⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U,
        wkpBaseCoordinateCLM W⟫_ℝ+
        ⟪wkpBaseCoordinateCLM U,
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) W⟫_ℝ+
        ⟪trace m U,trace m W⟫_ℝ := by
    simp only [L,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  have hz : L V=0 := by
    refine (denseRange_globalTestFunctionToUpperH1Linear m).induction_on V
      (isClosed_eq L.continuous continuous_const) ?_
    intro φ
    let W := globalTestFunctionToUpperH1Linear m φ
    have hb : (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] φ.1.toFun := by
      simpa only [W,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,baseIndex_toList,
        PDE.iteratedPartialDeriv] using halfspace_globalTest_coordinate_ae
          φ.1 (baseIndex (m+1) 1)
    have hd : (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) W :
        EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => (PDE.iteratedPartialDeriv [Fin.last m] φ.1.toFun) x := by
      simpa only [W,singleDerivIndex_toList] using halfspace_globalTest_coordinate_ae
        φ.1 (singleDerivIndex (m+1) (Fin.last m))
    have ht : (trace m W : EuclideanSpace ℝ (Fin m)→ℝ)
        =ᵐ[volume] smoothBoundaryValue φ.1.toFun := by
      change (trace m (globalTestFunctionToUpperH1Linear m φ) : _→ℝ)=ᵐ[volume] _
      rw [trace_smooth]
      exact globalTestFunctionBoundaryLinear_apply_ae m φ
    have h1 : ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U,
        wkpBaseCoordinateCLM W⟫_ℝ=
        ∫ x in HalfSpace.upper (m+1),
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U x*φ.1.toFun x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hb] with x hx
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hx]
      ring
    have h2 : ⟪wkpBaseCoordinateCLM U,
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) W⟫_ℝ=
        ∫ x in HalfSpace.upper (m+1),wkpBaseCoordinateCLM U x*
          (PDE.iteratedPartialDeriv [Fin.last m] φ.1.toFun) x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hx]
      ring
    have h3 : ⟪trace m U,trace m W⟫_ℝ=
        ∫ y : EuclideanSpace ℝ (Fin m),trace m U y*smoothBoundaryValue φ.1.toFun y := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht] with y hy
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hy]
      ring
    have h0 := native_Hilbert_halfspace_normal_green U φ
    rw [heval,h1,h2,h3]
    simp only [PDE.iteratedPartialDeriv] at h0 ⊢
    linarith only [h0]
  rw [heval] at hz
  linarith only [hz]

end WeightedCalderon.CriticalRegularity
