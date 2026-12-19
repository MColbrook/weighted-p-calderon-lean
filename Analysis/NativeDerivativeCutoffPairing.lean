module

public import NativeFluxPrimitivePairing

/-!
# Actual eta-times-coordinate-derivative compact tests and primitive pairing

The test chi_i=eta*partial_i eta is an actual smooth compact test with
support inside the original support. Its true L-infinity coordinate and
first derivative are computed by the pinned test-function Leibniz rule.
The genuine H1/H10 primitive pairing then exposes the exact second
cutoff derivative term, with no derivative bound or identity premise.
Reuse: PDEAtlas/Mathlib test-function calculus. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def nativeCutoffDerivativeProduct {n : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i : Fin n) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ) :=
  TestFunction.mul η (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η)

theorem nativeCutoffDerivativeProduct_tsupport {n : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i : Fin n) :
    tsupport (nativeCutoffDerivativeProduct η i).toFun ⊆ tsupport η.toFun := by
  change tsupport (fun x => η.toFun x*(TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η).toFun x)
    ⊆ tsupport η.toFun
  exact tsupport_mul_subset_left

theorem nativeCutoffDerivativeProduct_LpTop {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i : Fin n) :
    testFunctionLpTop (Ω := Ω) (nativeCutoffDerivativeProduct η i)=
      (testFunctionLpTop (Ω := Ω) η) • partialTestFunctionLpTop (Ω := Ω) η i := by
  unfold nativeCutoffDerivativeProduct
  rw [testFunctionLpTop_mul]
  rfl

theorem nativeCutoffDerivativeProduct_partialLpTop {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i k : Fin n) :
    partialTestFunctionLpTop (Ω := Ω) (nativeCutoffDerivativeProduct η i) k=
      partialTestFunctionLpTop (Ω := Ω) η k • partialTestFunctionLpTop (Ω := Ω) η i+
        testFunctionLpTop (Ω := Ω) η •
          partialTestFunctionLpTop (Ω := Ω)
            (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k := by
  unfold nativeCutoffDerivativeProduct
  rw [partialTestFunctionLpTop_mul]
  rfl

theorem native_flux_primitive_derivative_cutoff_pairing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (P T : WkpSpaceOn n 1 2 Ω) (i k : Fin n)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : tsupport η.toFun ⊆ Ω) :
    ⟪wkpCoordinateCLM (singleDerivIndex n k) P,
      (testFunctionLpTop (Ω := Ω) η) •
        (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)⟫_ℝ =
      -⟪wkpBaseCoordinateCLM P,
        testFunctionLpTop (Ω := Ω) η •
          (partialTestFunctionLpTop (Ω := Ω) η i • wkpCoordinateCLM (singleDerivIndex n k) T)+
        (partialTestFunctionLpTop (Ω := Ω) η k •
          (partialTestFunctionLpTop (Ω := Ω) η i • wkpBaseCoordinateCLM T)+
        testFunctionLpTop (Ω := Ω) η •
          (partialTestFunctionLpTop (Ω := Ω)
            (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k • wkpBaseCoordinateCLM T))⟫_ℝ := by
  have hh := native_flux_primitive_cutoff_integrationByParts hΩ P T k
    (nativeCutoffDerivativeProduct η i) ((nativeCutoffDerivativeProduct_tsupport η i).trans hη)
  rw [nativeCutoffDerivativeProduct_LpTop,nativeCutoffDerivativeProduct_partialLpTop] at hh
  simpa only [lpSMul_top_top_two_assoc,Lp.smul_add] using hh


end WeightedCalderon.CriticalRegularity
