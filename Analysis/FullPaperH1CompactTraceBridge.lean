module
public import FullPaperH01SourceBridge
public import OriginalCompactSmoothPhysicalTrace
/-! Every actual rough H1 extension with the original pure same-trace condition
has the SAME physical trace as the compact smooth datum. Only true exponent
casts, gradient AE compatibility and the genuine geometric trace kernel theorem
are used. No representative or trace certificate is an input. Codex AI;
attributed PDEAtlas/native trace and the checked full Sobolev bridges are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.GreenSource
open scoped ContDiff ENNReal Sobolev Gradient
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem physicalTraceTwo_eq_compact_of_sameTrace {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (U : Hk (m+1) 1 (D.carrier : Set (Space (m+1))))
    (phi : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (hSame : SameTrace D.carrier 2 (hkBase U) phi.toFun
      (h1Gradient U) (gradient phi.toFun)) :
    WeakProblem.physicalTraceTwo (toSourceDomain D) (toNativeHk U) =
      WeakProblem.physicalBoundaryValueTwo (toSourceDomain D)
        (WeakProblem.physicalFractionalTraceTwo (toSourceDomain D)
          (compactBoundaryLift (toSourceDomain D) phi)) := by
  let Ds := toSourceDomain D
  letI nativeAtlas : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (Ds.carrier : Set (Space (m+1))) := Ds.geometricAtlas
  letI pureAtlas : SobolevSpace.Boundary.C1ExtensionAtlas (m+1)
      (D.carrier : Set (Space (m+1))) := Ds.geometricAtlas
  let N := WeakProblem.sobolevExponentCast (D.carrier : Set (Space (m+1)))
    (by norm_num : (2 : ENNReal)=ENNReal.ofReal (2 : ℝ)) (toNativeHk U)
  have hbase : WeakProblem.atlasValue N=hkBase U :=
    native_exponentCast_base_eq _ _ _
  have hgrad : WeakProblem.atlasGradient N
      =ᵐ[domainMeasure D.carrier] h1Gradient U := by
    change (wkpGradientCLM (WeakProblem.sobolevExponentCast _ _ _) :
      Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier] h1Gradient U
    rw [native_exponentCast_gradient_eq]
    exact (h1Gradient_eq_native_ae U).symm
  have hSameCast : SameTrace D.carrier 2 (WeakProblem.atlasValue N)
      phi.toFun (WeakProblem.atlasGradient N) (gradient phi.toFun) := by
    rw [hbase]
    exact hasZeroTrace_congr_gradient_ae
      (hgrad.symm.mono (fun x hx => congrArg (fun v => v-gradient phi.toFun x) hx)) hSame
  have hSameNative : WeakProblem.SameTrace Ds.carrier 2
      (WeakProblem.atlasValue N) phi.toFun
      (WeakProblem.atlasGradient N) (gradient phi.toFun) :=
    (sameTrace_iff_source D.carrier 2 _ _ _ _).mp hSameCast
  have htrace : traceLp (2 : ℝ) N = WeakProblem.boundaryValue Ds
      (WeakProblem.originalSmoothBoundaryDatum (p := (2 : ℝ)) Ds (by norm_num)
        phi.toFun phi.contDiff) := by
    have he := (WeakProblem.geometricTrace_eq_iff_sameTrace Ds
      (WeakProblem.atlasSobolev_memW1p N)
      (WeakProblem.originalSmoothDatumMemW1p (p := (2 : ℝ)) Ds
        phi.toFun phi.contDiff)).mpr hSameNative
    have hr := WeakProblem.geometricTrace_originalSmoothBoundaryDatum
      (p := (2 : ℝ)) Ds (by norm_num) phi.toFun phi.contDiff
    have hall := he.trans hr
    change traceLp (2 : ℝ) (WeakProblem.atlasSobolev_memW1p N).toAtlasSobolev = _ at hall
    rwa [WeakProblem.atlasSobolev_roundTrip] at hall
  have hclass : traceLp (2 : ℝ) N = globalTestFunctionBoundaryLpLinear
      (Ω := (D.carrier : Set (Space (m+1)))) (ENNReal.ofReal (2 : ℝ))
        ⟨phi,subset_univ _⟩ := by
    rw [htrace,WeakProblem.originalSmoothBoundaryDatum_compact_eq_fractional_globalTest]
    change BoundaryFractional.physicalValue (2 : ℝ) _ = _
    rw [BoundaryFractional.physicalValue_fractionalTraceOperator,traceLp_classical]
    apply Lp.ext
    filter_upwards [globalTestFunctionBoundaryLpLinear_apply_ae
      (Ω := (Ds.carrier : Set (Space (m+1)))) (ENNReal.ofReal (2 : ℝ)) ⟨phi,subset_univ _⟩,
      globalTestFunctionBoundaryLpLinear_apply_ae
      (Ω := (D.carrier : Set (Space (m+1)))) (ENNReal.ofReal (2 : ℝ)) ⟨phi,subset_univ _⟩]
      with x hdx hx
    exact hdx.trans hx.symm
  calc
    WeakProblem.physicalTraceTwo Ds (toNativeHk U) =
        globalTestFunctionBoundaryLpLinear
          (Ω := (D.carrier : Set (Space (m+1)))) (2 : ENNReal)
          ⟨phi,subset_univ _⟩ := by
      unfold WeakProblem.physicalTraceTwo
      simp only [ContinuousLinearMap.comp_apply]
      change WeakProblem.realLpExponentCast
        (surfaceMeasure (D.carrier : Set (Space (m+1)))) _ (traceLp (2 : ℝ) N) = _
      rw [hclass,WeakProblem.realLpExponentCast_globalBoundaryTest]
    _ = WeakProblem.physicalBoundaryValueTwo Ds
        (WeakProblem.physicalFractionalTraceTwo Ds (compactBoundaryLift Ds phi)) := by
      rw [WeakProblem.physicalBoundaryValueTwo_fractionalTraceTwo,
        compactBoundaryLift_eq_globalTest Ds ⟨phi,subset_univ _⟩,
        WeakProblem.physicalTraceTwo_classical]
      apply Lp.ext
      filter_upwards [globalTestFunctionBoundaryLpLinear_apply_ae
        (Ω := (D.carrier : Set (Space (m+1)))) (2 : ENNReal) ⟨phi,subset_univ _⟩,
        globalTestFunctionBoundaryLpLinear_apply_ae
        (Ω := (Ds.carrier : Set (Space (m+1)))) (2 : ENNReal) ⟨phi,subset_univ _⟩]
        with x hx hdx
      exact hx.trans hdx.symm

end PalomarPaper
end
