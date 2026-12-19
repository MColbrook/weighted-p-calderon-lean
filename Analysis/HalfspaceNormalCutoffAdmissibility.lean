module

public import HalfspaceSecondOrderCutoffs
public import NativeHalfspacePrimitivePairing

/-! A true boundary-flat normal cutoff constructs H10 when multiplying ANY H1
state. Actual completed trace multiplication and ker(trace)=H10 prove the
admissibility; no trace or continuity of that state is assumed. The real
radial cutoff constructor separately proves its normal derivative is zero
on the whole flat boundary. The eta*D_normal eta product therefore yields
the genuine H10 test needed for integration of div(S).
Reuse attributed actual trace kernel/multiplier and smooth cutoff calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem halfspace_cutoff_mem_H10_of_boundary_zero {m : ℕ}
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hχ : ∀ y : EuclideanSpace ℝ (Fin m),χ.toFun (joinTangentialNormal (y,0))=0)
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    cutoffCLM χ T∈(h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  apply (halfspace_Hilbert_trace_eq_zero_iff_mem_H10 _).mp
  apply Lp.ext
  filter_upwards [halfspace_Hilbert_trace_cutoff_ae χ T,Lp.coeFn_zero ℝ 2 volume] with y hy hz
  rw [hy,hχ y,zero_mul,hz]
  rfl

theorem halfspace_normal_cutoff_derivative_product_mem_H10 {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (hη : ∀ y : EuclideanSpace ℝ (Fin m),
      PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0)
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    cutoffCLM (nativeCutoffDerivativeProduct η (Fin.last m)) T∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  apply halfspace_cutoff_mem_H10_of_boundary_zero
  intro y
  change η.toFun (joinTangentialNormal (y,0))*
    PDE.partialDeriv (Fin.last m) η.toFun (joinTangentialNormal (y,0))=0
  rw [hη y,mul_zero]

end WeightedCalderon.CriticalRegularity
