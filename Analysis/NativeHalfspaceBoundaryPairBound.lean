module

public import NativeHalfspacePrimitivePairing

/-! A true quantitative boundary contribution for the native primitive pairing.
Actual bulk bounds give actual completed trace bounds; the genuine trace
cutoff identity and L2 pairing give D*E times the L1 boundary-cutoff norm.
The states need only H1. No pointwise boundary state, zero trace, supplied
boundary estimate or native-execution bound is assumed. The contribution
is retained explicitly and does not by itself prove boundary oscillation.
Reuse attributed actual Hilbert trace-order, cutoff multiplication and
completed Green proofs. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_trace_cutoff_pair_abs_le {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|wkpBaseCoordinateCLM P x|≤D)
    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|wkpBaseCoordinateCLM T x|≤E) :
    |⟪trace m P,trace m (cutoffCLM χ T)⟫_ℝ|≤
      D*E*(∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue χ.toFun y|) := by
  have hτP := halfspace_Hilbert_trace_abs_le_of_height_bound P (C := 0)
    (D := D) (by norm_num) (by simpa only [zero_mul,add_zero] using hP)
  have hτT := halfspace_Hilbert_trace_abs_le_of_height_bound T (C := 0)
    (D := E) (by norm_num) (by simpa only [zero_mul,add_zero] using hT)
  have hcut := halfspace_Hilbert_trace_cutoff_ae χ T
  let g := smoothBoundaryValue χ.toFun
  have hg : Integrable g :=
    (smoothBoundaryValue_continuous χ.contDiff.continuous).integrable_of_hasCompactSupport
      (smoothBoundaryValue_hasCompactSupport χ.hasCompactSupport)
  have hi : Integrable (fun y : EuclideanSpace ℝ (Fin m) =>
      trace m P y*trace m (cutoffCLM χ T) y) :=
    (Lp.memLp (trace m P)).integrable_mul (Lp.memLp (trace m (cutoffCLM χ T)))
  have hb : ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      |trace m P y*trace m (cutoffCLM χ T) y|≤D*E*|g y| := by
    filter_upwards [hτP,hτT,hcut] with y hpy hty hcy
    change trace m (cutoffCLM χ T) y=g y*trace m T y at hcy
    calc
      _=|trace m P y| *(|g y| *|trace m T y|) := by rw [hcy,abs_mul,abs_mul]
      _≤D*(|g y| *E) := mul_le_mul hpy
        (mul_le_mul_of_nonneg_left hty (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD
      _=D*E*|g y| := by ring
  have hInner : ⟪trace m P,trace m (cutoffCLM χ T)⟫_ℝ=
      ∫ y : EuclideanSpace ℝ (Fin m),trace m P y*trace m (cutoffCLM χ T) y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp only [RCLike.inner_apply,conj_trivial]
      ring
  rw [hInner]
  calc
    _≤∫ y : EuclideanSpace ℝ (Fin m),|trace m P y*trace m (cutoffCLM χ T) y| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y : EuclideanSpace ℝ (Fin m) => trace m P y*trace m (cutoffCLM χ T) y)
    _≤∫ y : EuclideanSpace ℝ (Fin m),D*E*|g y| := by
      apply integral_mono_ae hi.norm (hg.norm.const_mul (D*E))
      simpa only [Real.norm_eq_abs] using! hb
    _=D*E*(∫ y : EuclideanSpace ℝ (Fin m),|g y|) := by rw [integral_const_mul]

theorem native_halfspace_primitive_cutoff_boundary_abs_le {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (hP : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|wkpBaseCoordinateCLM P x|≤D)
    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),|wkpBaseCoordinateCLM T x|≤E) :
    |⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ • wkpBaseCoordinateCLM T⟫_ℝ+
      ⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ (Fin.last m) •
          wkpBaseCoordinateCLM T⟫_ℝ|≤
      D*E*(∫ y : EuclideanSpace ℝ (Fin m),|smoothBoundaryValue χ.toFun y|) := by
  have hg := native_halfspace_primitive_cutoff_pairing_with_trace P T χ
  have heq :
      ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ • wkpBaseCoordinateCLM T⟫_ℝ+
      ⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ (Fin.last m) •
          wkpBaseCoordinateCLM T⟫_ℝ=
      -⟪trace m P,trace m (cutoffCLM χ T)⟫_ℝ := by linarith only [hg]
  rw [heq,abs_neg]
  exact native_halfspace_trace_cutoff_pair_abs_le P T χ D E hD hE hP hT

end WeightedCalderon.CriticalRegularity
