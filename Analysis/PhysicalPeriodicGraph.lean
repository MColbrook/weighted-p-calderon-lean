module

public import PhysicalPeriodicJets
public import PDE.FDeriv.PartialDeriv.Energy

/-!
# Uniform physical W1-infinity graphs and Lipschitz representatives

Both the bounded graph and its global Lipschitz representative are
constructed from the genuine constant-plus-compact periodic function.
Their common cap is independent of h; only the required 1/h factor occurs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem exists_physicalAffinePeriodic_W1Top
    (b : Fin n) (c : ℝ) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ A : W^{1,∞}(ℝ^n), ∃ Lip : NNReal,
        (∀ a : DerivIndex n 1,
          ((A : WkpAmbientOn n 1 ∞ Set.univ) a : Space n → ℝ) =ᵐ[volume]
            PDE.iteratedPartialDeriv a.toList (physicalAffinePeriodicFunction b c χ F h)) ∧
        LipschitzWith Lip (physicalAffinePeriodicFunction b c χ F h) ∧
        (Lip : ℝ) ≤ (n : ℝ) * B / h ∧
        ‖wkpBaseCoordinateCLM A‖ ≤ B ∧ ‖A‖ ≤ B / h := by
  obtain ⟨B, hB, hbound⟩ := physicalAffinePeriodic_scaled_word_bound b c χ hχ hχc F hF T hT hFp 1
  refine ⟨B, hB, fun h hh hh1 => ?_⟩
  let f := physicalAffinePeriodicFunction b c χ F h
  have hf : ContDiff ℝ ∞ f := physicalAffinePeriodicFunction_contDiff b c χ hχ F hF h
  have hrowBound (a : DerivIndex n 1) (x : Space n) :
      |iteratedCoordinateDerivative a.toList f x| ≤ B / h := by
    apply (le_div_iff₀ hh).mpr
    have hbnd := hbound h hh hh1 a.toList a.toList_length_le x
    rw [← iteratedCoordinateDerivative_eq_atlas] at hbnd
    have hp : h ≤ h ^ a.toList.length := by
      rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
      · simpa only [baseIndex_toList, List.length_nil, pow_zero] using hh1
      · simp only [singleDerivIndex_toList, List.length_singleton, pow_one, le_refl]
    have he := mul_le_mul_of_nonneg_right hp (abs_nonneg (iteratedCoordinateDerivative a.toList f x))
    nlinarith only [he, hbnd]
  obtain ⟨A, hrows, hnorm⟩ := exists_wholeTopSobolev_of_bound f hf (B / h) (div_nonneg hB hh.le) hrowBound
  have hrows' (a : DerivIndex n 1) :
      ((A : WkpAmbientOn n 1 ∞ Set.univ) a : Space n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv a.toList f := by
    simpa only [iteratedCoordinateDerivative_eq_atlas] using hrows a
  have hbase : ‖wkpBaseCoordinateCLM A‖ ≤ B := by
    apply Lp.norm_top_le_of_ae_bound hB
    have hr := hrows' (baseIndex n 1)
    simp only [baseIndex_toList, PDE.iteratedPartialDeriv] at hr
    simp only [SobolevSpace.domainMeasure, Measure.restrict_univ]
    filter_upwards [hr] with x hx
    change ‖((A : WkpAmbientOn n 1 ∞ Set.univ) (baseIndex n 1) : Space n → ℝ) x‖ ≤ B
    rw [hx, Real.norm_eq_abs]
    simpa only [List.length_nil, pow_zero, PDE.iteratedPartialDeriv, one_mul] using hbound h hh hh1 [] (by simp) x
  have hpartial (i : Fin n) (x : Space n) : ‖PDE.partialDeriv i f x‖ ≤ B / h := by
    apply (le_div_iff₀ hh).mpr
    simpa only [Real.norm_eq_abs, List.length_singleton, pow_one, PDE.iteratedPartialDeriv, mul_comm]
      using hbound h hh hh1 [i] (by simp) x
  have hfd (x : Space n) : ‖fderiv ℝ f x‖ ≤ (n : ℝ) * B / h := by
    calc
      _ ≤ ∑ i : Fin n, ‖PDE.partialDeriv i f x‖ := PDE.norm_fderiv_le_sum_norm_partialDeriv f x
      _ ≤ ∑ _i : Fin n, B / h := Finset.sum_le_sum (fun i _ => hpartial i x)
      _ = _ := by simp; ring
  let Lip : NNReal := ⟨(n : ℝ) * B / h, by positivity⟩
  have hLip : LipschitzWith Lip f := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hf.differentiable (by simp))
    intro x
    exact_mod_cast hfd x
  exact ⟨A, Lip, hrows', hLip, le_rfl, hbase, hnorm⟩


end WeightedCalderon.Profile
