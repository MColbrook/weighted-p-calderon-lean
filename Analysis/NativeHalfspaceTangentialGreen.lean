module

public import NativeHalfspaceH1Green
public import NativeHalfspacePrimitivePairing
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.BoundaryCutoff

/-! Actual tangential Green identities for arbitrary native halfspace H1 states.
The pinned boundary-cutoff weak derivative theorem removes the boundary
support restriction in a genuine tangential direction. Actual smooth H1
density then gives the TWO-H1 pairing, with no trace or C0 premise.
Combining it with the proved normal Green identity exposes the EXACT
boundary potential in the position curl; that term is retained.
Reuse PDEAtlas Team Apache-2.0 BoundaryCutoff at pinned commit
5667695a5658fd715b2b0066e961f33fe056b258 and attributed native density/trace.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem native_Hilbert_halfspace_tangential_green {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (φ : GlobalTestFunction m) (i : Fin (m+1)) (hi : i≠Fin.last m) :
    (∫ x in HalfSpace.upper (m+1),wkpBaseCoordinateCLM U x*(PDE.partialDeriv i φ.1.toFun) x)+
      (∫ x in HalfSpace.upper (m+1),
        wkpCoordinateCLM (singleDerivIndex (m+1) i) U x*φ.1.toFun x)=0 := by
  have hw : HasWeakDerivativeOn (HalfSpace.upper (m+1)) [i] (wkpBaseCoordinateCLM U)
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U) := by
    simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply]
      using U.property (singleDerivIndex (m+1) i)
  have hl : PDE.Common.lastIndex (n := m+1)=Fin.last m := rfl
  have h := HigherOrderReflection.integral_mul_partialDeriv_eq_neg_of_boundary
    (m+1) 2 i (wkpBaseCoordinateCLM U)
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U) hw φ.1
      (fun hn => (hi (hn.trans hl)).elim)
  change (∫ x in HalfSpace.upper (m+1),wkpBaseCoordinateCLM U x*(PDE.partialDeriv i φ.1.toFun) x)=
    -(∫ x in HalfSpace.upper (m+1),wkpCoordinateCLM (singleDerivIndex (m+1) i) U x*φ.1.toFun x) at h
  linarith only [h]

theorem native_halfspace_H1_tangential_green {m : ℕ}
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (i : Fin (m+1)) (hi : i≠Fin.last m) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) U,wkpBaseCoordinateCLM V⟫_ℝ+
      ⟪wkpBaseCoordinateCLM U,wkpCoordinateCLM (singleDerivIndex (m+1) i) V⟫_ℝ=0 := by
  let L : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))→L[ℝ]ℝ :=
    (innerSL ℝ (wkpCoordinateCLM (singleDerivIndex (m+1) i) U)).comp wkpBaseCoordinateCLM+
      (innerSL ℝ (wkpBaseCoordinateCLM U)).comp
        (wkpCoordinateCLM (singleDerivIndex (m+1) i))
  have heval (W : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
      L W=⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) U,wkpBaseCoordinateCLM W⟫_ℝ+
        ⟪wkpBaseCoordinateCLM U,wkpCoordinateCLM (singleDerivIndex (m+1) i) W⟫_ℝ := by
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
    have hd : (wkpCoordinateCLM (singleDerivIndex (m+1) i) W :
        EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => (PDE.iteratedPartialDeriv [i] φ.1.toFun) x := by
      simpa only [W,singleDerivIndex_toList] using
        halfspace_globalTest_coordinate_ae φ.1 (singleDerivIndex (m+1) i)
    have h1 : ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) U,wkpBaseCoordinateCLM W⟫_ℝ=
        ∫ x in HalfSpace.upper (m+1),
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x*φ.1.toFun x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hb] with x hx
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hx]
      ring
    have h2 : ⟪wkpBaseCoordinateCLM U,wkpCoordinateCLM (singleDerivIndex (m+1) i) W⟫_ℝ=
        ∫ x in HalfSpace.upper (m+1),wkpBaseCoordinateCLM U x*
          (PDE.iteratedPartialDeriv [i] φ.1.toFun) x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      simp only [RCLike.inner_apply,conj_trivial]
      rw [hx]
      ring
    have h0 := native_Hilbert_halfspace_tangential_green U φ i hi
    rw [heval,h1,h2]
    simp only [PDE.iteratedPartialDeriv] at h0 ⊢
    linarith only [h0]
  rw [heval] at hz
  exact hz

theorem native_halfspace_H1_tangential_cutoff_pairing {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (i : Fin (m+1)) (hi : i≠Fin.last m)
    (χ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) P,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ • wkpBaseCoordinateCLM T⟫_ℝ=
      -⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ •
          wkpCoordinateCLM (singleDerivIndex (m+1) i) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ i •
          wkpBaseCoordinateCLM T⟫_ℝ := by
  have h := native_halfspace_H1_tangential_green P (cutoffCLM χ T) i hi
  rw [native_H1_cutoff_base_eq,native_H1_cutoff_derivative] at h
  linarith only [h]

theorem native_halfspace_position_curl_green {m : ℕ}
    (P Q V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (i : Fin (m+1)) (hi : i≠Fin.last m) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) Q,wkpBaseCoordinateCLM V⟫_ℝ=
      -⟪wkpBaseCoordinateCLM P,
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ+
      ⟪wkpBaseCoordinateCLM Q,wkpCoordinateCLM (singleDerivIndex (m+1) i) V⟫_ℝ-
      ⟪trace m P,trace m V⟫_ℝ := by
  have hn := native_halfspace_H1_normal_green P V
  have ht := native_halfspace_H1_tangential_green Q V i hi
  rw [inner_sub_left]
  linarith only [hn,ht]

end WeightedCalderon.CriticalRegularity
