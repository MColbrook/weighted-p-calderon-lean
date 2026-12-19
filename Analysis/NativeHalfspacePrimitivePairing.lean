module

public import NativeHalfspaceH1Green
public import NativeDerivativeCutoffPairing
public import NonsymmetricH1CutoffEnergy
public import HalfspaceCutoffTrace

/-! Exact weak primitive pairing for cutoffs which TOUCH the flat boundary.
For arbitrary actual H1 primitives the completed boundary trace term is
retained. For a genuine H10 primitive it vanishes by the proved trace
kernel, with no restriction that the smooth cutoff stay inside the domain.
This is the actual interface for the source flux DIFFERENCE Q-S, whose
zero trace is already constructed, rather than a false zero trace of S.
Reuse attributed native completed Green, cutoff weak Leibniz and trace
kernel proofs. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem native_H1_cutoff_base_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) :
    wkpBaseCoordinateCLM (cutoffCLM χ T)=
      testFunctionLpTop (Ω := Ω) χ • wkpBaseCoordinateCLM T := by
  apply Lp.ext
  filter_upwards [cutoffCLM_base_apply_ae χ T,testFunctionLpTop_apply_ae (Ω := Ω) χ,
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testFunctionLpTop (Ω := Ω) χ)
      (wkpBaseCoordinateCLM T)] with x hl hχ hr
  change wkpBaseCoordinateCLM (cutoffCLM χ T) x=χ.toFun x*wkpBaseCoordinateCLM T x at hl
  change wkpBaseCoordinateCLM (cutoffCLM χ T) x=_
  rw [hl,hr]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,hχ]

theorem native_halfspace_primitive_cutoff_pairing_with_trace {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ • wkpBaseCoordinateCLM T⟫_ℝ=
      -⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ (Fin.last m) •
          wkpBaseCoordinateCLM T⟫_ℝ-
      ⟪trace m P,trace m (cutoffCLM χ T)⟫_ℝ := by
  have h := native_halfspace_H1_normal_green P (cutoffCLM χ T)
  rw [native_H1_cutoff_base_eq,native_H1_cutoff_derivative] at h
  linarith only [h]

theorem native_halfspace_H10_primitive_cutoff_pairing {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hP : P∈(h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,
      testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ • wkpBaseCoordinateCLM T⟫_ℝ=
      -⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T+
        partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) χ (Fin.last m) •
          wkpBaseCoordinateCLM T⟫_ℝ := by
  have h := native_halfspace_primitive_cutoff_pairing_with_trace P T χ
  have hzero := (halfspace_Hilbert_trace_eq_zero_iff_mem_H10 P).mpr hP
  simpa only [hzero,inner_zero_left,sub_zero] using h

end WeightedCalderon.CriticalRegularity
