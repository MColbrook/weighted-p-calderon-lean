module

public import EllipticCutoffFamilies
public import PDE.Elliptic.Variational.DivergenceForm

/-!
# Uniform global elliptic W1-infinity coefficients with actual representatives

All full source coefficient graphs are constructed from their literal
common-cutoff functions. One bound controls every entry, their base norms,
their W1-infinity norms divided by h and the global Lipschitz constants.
The principal matrix has the exact fixed positive floor globally.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem exists_extendedFullLinear_uniform_graphs (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχnonneg : ∀ x, 0 ≤ χ x) :
    ∃ ε B : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ ε →
      ∃ A : FullLinearCoefficientIndex n → W^{1,∞}(ℝ^n),
      ∃ Lip : FullLinearCoefficientIndex n → NNReal,
        (∀ t, ∀ α : DerivIndex n 1,
          ((A t : WkpAmbientOn n 1 ∞ Set.univ) α : Space n → ℝ) =ᵐ[volume]
            PDE.iteratedPartialDeriv α.toList (extendedFullLinearCoefficient a b p E G χ h t)) ∧
        (∀ t, LipschitzWith (Lip t) (extendedFullLinearCoefficient a b p E G χ h t)) ∧
        (∀ t, (Lip t : ℝ) ≤ (n : ℝ) * B / h) ∧
        (∀ t, ‖wkpBaseCoordinateCLM (A t)‖ ≤ B) ∧
        (∀ t, ‖A t‖ ≤ B / h) ∧
        AEUniformlyElliptic
          (fun i j => wkpBaseCoordinateCLM (A (.inr (.inr (i,j))))) (modelEllipticityLower p / 2) := by
  classical
  have hsingle (t : FullLinearCoefficientIndex n) := exists_physicalAffinePeriodic_W1Top b
    (fullLinearExtensionConstant p t) χ hχ hχc (fullLinearExtensionFamily a b p E G t)
    (fullLinearExtensionFamily_contDiff a b p E G hE hG t)
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp)
    (fullLinearExtensionFamily_periodic a b p hp E G hE hEp hGp t)
  choose B hB hA using hsingle
  let D : ℝ := ∑ t : FullLinearCoefficientIndex n, B t
  have hD : 0 ≤ D := Finset.sum_nonneg (fun t _ => hB t)
  have hBD (t) : B t ≤ D := Finset.single_le_sum (fun s _ => hB s) (Finset.mem_univ t)
  obtain ⟨ε, he, he1, hell⟩ := exists_extendedFullLinear_uniform_ellipticity a b p hp E G hE hEp χ hχc hχnonneg
  refine ⟨ε, D, he, he1, hD, fun h hh hhε => ?_⟩
  choose A Lip hrows hLip hLipBound hBase hNorm using fun t => hA t h hh (hhε.trans he1)
  refine ⟨A, Lip, hrows, hLip, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hLipBound t).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBD t) (Nat.cast_nonneg n)) hh.le)
  · intro t
    exact (hBase t).trans (hBD t)
  · intro t
    exact (hNorm t).trans (div_le_div_of_nonneg_right (hBD t) hh.le)
  · refine ⟨half_pos (modelEllipticityLower_pos p hp), ?_⟩
    have hbase := ae_all_iff.mpr (fun i : Fin n => ae_all_iff.mpr (fun j : Fin n =>
      hrows (.inr (.inr (i,j))) (baseIndex n 1)))
    simp only [SobolevSpace.domainMeasure, Measure.restrict_univ]
    filter_upwards [hbase] with x hx
    intro ξ
    have hb := hell h hh hhε x ξ
    simpa only [wkpBaseCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv,
      hx, pow_two, extendedFullLinearCoefficient] using! hb


end WeightedCalderon.Profile
