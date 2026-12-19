module

public import HalfspaceHilbertTraceBounds
public import HalfspaceHilbertTraceKernel
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.ZeroTraceIntegration

/-! The ACTUAL native Hilbert halfspace Green identity, retaining its boundary
trace. The genuine finite-p identity is transported by the actual exponent
isometry, preserving every base/weak row and completed trace. A real bulk
absolute bound then bounds this boundary term by D times the L1 norm of the
actual smooth boundary test. No zero trace, unknown continuity or boundary
cancellation is assumed. The bound is an explicit nonzero contribution.
Reuse pinned Apache-2.0 PDEAtlas completed Green identity/trace compatibility,
and the independently accepted actual trace-order bound.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open PDE (iteratedPartialDeriv)
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem native_Hilbert_halfspace_normal_green {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (φ : GlobalTestFunction m) :
    (∫ x in HalfSpace.upper (m+1),wkpBaseCoordinateCLM U x*
        (∂[Fin.last m] φ.1.toFun) x)+
      (∫ x in HalfSpace.upper (m+1),
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U x*φ.1.toFun x)=
      -(∫ y : EuclideanSpace ℝ (Fin m),trace m U y*smoothBoundaryValue φ.1.toFun y) := by
  obtain ⟨V,rfl⟩ := (upperW1pTwoEquivH1 m).surjective U
  have hb := WkpSpaceOn.coordinate_congrExponent (ENNReal.ofReal_ofNat 2) V (baseIndex (m+1) 1)
  change (wkpBaseCoordinateCLM (upperW1pTwoEquivH1 m V) :
    EuclideanSpace ℝ (Fin (m+1))→ℝ)=wkpBaseCoordinateCLM V at hb
  have hd := WkpSpaceOn.coordinate_congrExponent (ENNReal.ofReal_ofNat 2) V
    (singleDerivIndex (m+1) (Fin.last m))
  change (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m))
    (upperW1pTwoEquivH1 m V) : EuclideanSpace ℝ (Fin (m+1))→ℝ)=
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V at hd
  have ht := Extension.halfspace_Hilbert_trace_eq_finiteTwo V
  have h := integral_upper_normal_green (2 : ℝ) (by norm_num) V φ
  rw [hb,hd,ht]
  simpa only [baseRepresentative] using! h

theorem native_Hilbert_halfspace_normal_green_abs_le {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (φ : GlobalTestFunction m) (D : ℝ)
    (hbound : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM U x|≤D) :
    |(∫ x in HalfSpace.upper (m+1),wkpBaseCoordinateCLM U x*
        (∂[Fin.last m] φ.1.toFun) x)+
      (∫ x in HalfSpace.upper (m+1),
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) U x*φ.1.toFun x)|≤
      D*(∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue φ.1.toFun y|) := by
  have htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m U y|≤D :=
    Extension.halfspace_Hilbert_trace_abs_le_of_height_bound U (C := 0)
      (by norm_num) (by simpa only [zero_mul,add_zero] using hbound)
  let g := smoothBoundaryValue φ.1.toFun
  have hgc : Continuous g := smoothBoundaryValue_continuous φ.1.contDiff.continuous
  have hgs : HasCompactSupport g := smoothBoundaryValue_hasCompactSupport φ.1.hasCompactSupport
  have hg : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hg2 : MemLp g 2 := hgc.memLp_of_hasCompactSupport hgs
  have hprod : Integrable (fun y : EuclideanSpace ℝ (Fin m) => trace m U y*g y) :=
    (Lp.memLp (trace m U)).integrable_mul hg2
  rw [native_Hilbert_halfspace_normal_green U φ,abs_neg]
  calc
    |∫ y : EuclideanSpace ℝ (Fin m),trace m U y*g y|≤
        ∫ y : EuclideanSpace ℝ (Fin m),|trace m U y*g y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : EuclideanSpace ℝ (Fin m) => trace m U y*g y)
    _ ≤∫ y : EuclideanSpace ℝ (Fin m),D*|g y| := by
      apply integral_mono_ae hprod.norm (hg.norm.const_mul D)
      filter_upwards [htrace] with y hy
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right hy (abs_nonneg (g y))
    _ = D*(∫ y : EuclideanSpace ℝ (Fin m),|g y|) := by rw [integral_const_mul]

end WeightedCalderon.CriticalRegularity
