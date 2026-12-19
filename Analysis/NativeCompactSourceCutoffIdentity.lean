module

public import MatrixSmoothSourcePointValue
public import CollarKernelWordRepresentation

/-!
# A true source cutoff fixes the actual compact native L2 forcing

The proof uses actual Lp multiplication representatives and the original
globally compact smooth function.  Outside its true support the function is
zero; on the support the actual cutoff equals one.  No point evaluation of an
Lp equivalence class is assumed.  Mathlib/PDEAtlas Lp representatives and
previous native compact-source identities are reused (Apache-2.0).
New Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.PhysicalExterior

open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "X" => Space n

theorem actual_cutoff_fixes_native_compact_source
    (Ω N : Set X) (ψ : SmoothTest (⊤ : Opens X))
    (hψ : EqOn (ψ : X → ℝ) (fun _ => 1) N)
    (φ : SmoothTest (⊤ : Opens X))
    (hφ : tsupport (φ : X → ℝ)⊆N) :
    mulLpLeft (testFunctionLpTop (Ω := Ω) ψ)
      (nativeCompactTestSource Ω φ) = nativeCompactTestSource Ω φ := by
  apply Lp.ext
  filter_upwards [
    mulLpLeft_apply_ae (testFunctionLpTop (Ω := Ω) ψ)
      (nativeCompactTestSource Ω φ),
    testFunctionLpTop_apply_ae (Ω := Ω) ψ,
    nativeCompactTestSource_ae Ω φ] with x hmul hcut hsource
  rw [hmul, hcut, hsource]
  change (ψ : X → ℝ) x * φ x = φ x
  by_cases hx : x∈tsupport (φ : X → ℝ)
  · rw [hψ (hφ hx), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem actual_cutoff_fixes_domain_compact_source
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (N : Set (Space (m+1)))
    (ψ : SmoothTest (⊤ : Opens (Space (m+1))))
    (hψ : EqOn (ψ : Space (m+1) → ℝ) (fun _ => 1) N)
    (φ : SmoothTest D.carrier)
    (hφ : tsupport (φ : Space (m+1) → ℝ)⊆N) :
    mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
      (compactTestSource D.carrier D.bounded φ) =
        compactTestSource D.carrier D.bounded φ := by
  rw [←nativeCompactTestSource_eq_compactTestSource D φ]
  exact actual_cutoff_fixes_native_compact_source
    (D.carrier : Set (Space (m+1))) N ψ hψ (globalizeNativeTest φ) hφ

end WeightedCalderon.PhysicalExterior
