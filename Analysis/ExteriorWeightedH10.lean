module
public import ExteriorCappedTests
public import CappedWeightedPowerSize

/-! Genuine GLOBAL H10 weighted half-power graphs from actual signed tails.
The true capped weighted half-power map is smooth and globally Lipschitz
for each fixed cap. The actual compact perturbation exterior gate preserves
Lipschitz continuity and vanishes on the source cube. Real native trace
order-ideal/weak chain rule therefore constructs H10 graphs, including every
weak derivative and their literal squared size. No unknown gradient band,
cutoff inside the physical domain or Sobolev/test certificate is supplied.
The actual source constructor separately supplies the genuine signed tails.
Reuse attributed capped weighted calculus/native trace testing; Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary SobolevSpace.Approximation.UpToBoundary
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 def exteriorWeightedPowerSize {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) : ℝ :=
    (nativeExteriorGate A (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))^2*
      cappedWeightedPowerSize p ε L r τ W x

 theorem exists_native_exterior_weighted_power_H10_graphs {m : ℕ}
    {Ω : Set (Space (m+1))} [hΩ : C1ExtensionAtlas (m+1) Ω]
    (P : InwardPartition Ω) (hΩb : Bornology.IsBounded Ω)
    (W : WkpSpaceOn (m+1) 2 2 Ω) (K : ℝ) (hK : 0 ≤ K)
    (Tplus Tminus : Fin (m+1) → H10SpaceOn (m+1) Ω)
    (hplus : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,∀ i,
      baseRepresentative (Tplus i).val x=
        max (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0)
    (hminus : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,∀ i,
      baseRepresentative (Tminus i).val x=
        max (-wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x i-K) 0)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ) :
    ∃ G : Fin (m+1) → H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,∀ j,
        baseRepresentative (G j).val x=
          nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
            (cappedWeightedPowerMap p ε L r τ) (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) j) ∧
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,∀ j k,
        wkpCoordinateCLM (singleDerivIndex (m+1) k) (G j).val x=
          fderiv ℝ (nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
            (cappedWeightedPowerMap p ε L r τ : Space (m+1) → Space (m+1)))
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
              (wkpGradientCLM (partialDerivCLM k W) x) j) ∧
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) Ω,
        (∑ j : Fin (m+1),(baseRepresentative (G j).val x)^2)=
          exteriorWeightedPowerSize p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ W x := by
  let A := ((m+1 : ℕ) : ℝ)*K^2
  let J := (cappedWeightedPowerMap p ε L r τ : Space (m+1) → Space (m+1))
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hJ : ContDiff ℝ ∞ J := cappedWeightedPowerMap_contDiff p ε L r τ hε hL hτ
  obtain ⟨C,hLip⟩ := exists_lipschitz_nativeExteriorFlux A hA J hJ
    (cappedWeightedPowerMap_lipschitz p ε L r τ hp hε hL hr hτ)
  have hzero (q : Space (m+1)) (hq : ∀ i,|q i| ≤ K) : nativeExteriorFlux A J q=0 :=
    nativeExteriorFlux_zero_on_cube K hK J q hq
  obtain ⟨G,hG,hDG⟩ := exists_native_H10_cube_vanishing_gradient_tests P hΩb W K hK C
    (nativeExteriorFlux A J) ((nativeExteriorFlux_smooth A J hJ).of_le (by simp))
    hLip hzero Tplus Tminus hplus hminus
  refine ⟨G,hG,hDG,?_⟩
  filter_upwards [hG] with x hx
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  calc
    (∑ j : Fin (m+1),(baseRepresentative (G j).val x)^2)=‖nativeExteriorFlux A J a‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl (fun j hj => congrArg (fun z : ℝ => z^2) (hx j))
    _ = (nativeExteriorGate A a)^2*‖J a‖^2 := by
      simp only [nativeExteriorFlux,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    _ = _ := by
      rw [cappedWeightedPowerMap_norm_sq p ε L r τ hε hL hτ a]
      rfl

end WeightedCalderon.Extension
