module
public import NativeGradientTraceTesting
public import ExteriorGradientGate
public import CappedUniformStructure

/-! Constructed exterior capped-power H10 gradient tests.
The true capped radial flux is multiplied by the actual smooth exterior
gate. Its real global Lipschitz constant is proved from compact smooth
perturbation, and its cube vanishing is derived. The actual H2 weak chain
rule and signed-tail trace ideal then construct all H10 test graphs. No
cutoff support inside the domain, unknown gradient cap, classical gradient
or assumed nonlinear-test admissibility is supplied. The actual signed
component H10 tails remain inputs to be obtained from the source trace.
Reuse the attributed actual capped constitutive calculus, weak chain rule,
Mathlib smooth-transition/compact Lipschitz proofs and native trace kernel.
New assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary SobolevSpace.Approximation.UpToBoundary
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_native_exterior_capped_gradient_tests {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : C1ExtensionAtlas (m+1) Ω]
    (P : InwardPartition Ω) (hΩb : Bornology.IsBounded Ω)
    (W : WkpSpaceOn (m+1) 2 2 Ω) (K : ℝ) (hK : 0 ≤ K)
    (Tplus Tminus : Fin (m+1) → H10SpaceOn (m+1) Ω)
    (hplus : ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ i,
      baseRepresentative (Tplus i).val x=
        max (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0)
    (hminus : ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ i,
      baseRepresentative (Tminus i).val x=
        max (-wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0)
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) :
    ∃ T : Fin (m+1) → H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,∀ j,
        baseRepresentative (T j).val x=
          nativeExteriorGate (((m+1 : ℕ) : ℝ)*K^2)
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) *
          cappedRegularizedFlux (r+2) 1 1 τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) j) ∧
      ∀ᵐ x ∂domainMeasure (m+1) Ω,∀ j k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (T j).val x=
          fderiv ℝ (nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
            (cappedRegularizedFlux (r+2) 1 1 τ :
              EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))))
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x) j := by
  let J : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)) :=
    cappedRegularizedFlux (r+2) 1 1 τ
  have hJ : ContDiff ℝ ∞ J := cappedRegularizedFlux_contDiff (r+2) 1 1 τ (by norm_num) hτ
  have hp : 1 < r+2 := by linarith
  have hL := cappedRegularizedFlux_lipschitz (E := EuclideanSpace ℝ (Fin (m+1)))
    (r+2) 1 1 τ hp (by norm_num) (by norm_num) hτ
  have hA : 0 ≤ (((m+1 : ℕ) : ℝ)*K^2) := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  obtain ⟨B,hB⟩ := exists_lipschitz_nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2) hA J hJ hL
  obtain ⟨T,hT,hDT⟩ := exists_native_H10_cube_vanishing_gradient_tests P hΩb W K hK B
    (nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2) J)
    ((nativeExteriorFlux_smooth _ J hJ).of_le (by simp)) hB
    (fun q hq => nativeExteriorFlux_zero_on_cube K hK J q hq) Tplus Tminus hplus hminus
  refine ⟨T,?_,hDT⟩
  filter_upwards [hT] with x hx j
  simpa only [nativeExteriorFlux,PiLp.smul_apply,smul_eq_mul] using hx j

end WeightedCalderon.Extension
