module

public import PeriodicSobolevMultiplier
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum

/-!
# Physical L-infinity jet rows of constant plus compact periodic coefficients

The row classes are constructed from their actual smooth classical
representatives. Every derivative word is permitted, with one cap per
finite order for h^|word| times the genuine L-infinity norm. No supplied
jet graph, membership or semiclassical budget is used.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff

variable {n : ℕ}

def physicalAffinePeriodicFunction (b : Fin n) (c : ℝ) (χ : Space n → ℝ)
    (F : (Space n × ℝ) × ℝ → ℝ) (h : ℝ) : Space n → ℝ :=
  fun x => c + phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h x

theorem physicalAffinePeriodicFunction_contDiff (b : Fin n) (c : ℝ)
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (h : ℝ) :
    ContDiff ℝ ∞ (physicalAffinePeriodicFunction b c χ F h) :=
  contDiff_const.add (phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const
    ((hχ.comp contDiff_fst.fst).mul hF) h)

theorem compactPeriodic_scaled_word_bound
    (b : Fin n) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F) (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ β : List (Fin n), β.length ≤ r → ∀ x : Space n,
        h ^ β.length * |PDE.iteratedPartialDeriv β
          (phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h) x| ≤ D := by
  obtain ⟨D, hD, hb⟩ := exists_compactPeriodic_scaled_derivative_bound b χ hχ hχc F hF T hT hFp r
  refine ⟨D, hD, fun h hh hh1 β hβ x => ?_⟩
  let a := derivIndexOfList (n := n) (k := r) β hβ
  have hp : a.toList.Perm β := derivIndexOfList_toList_perm β hβ
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h) :=
    (phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const
      ((hχ.comp contDiff_fst.fst).mul hF) h).of_le (by exact_mod_cast le_top)
  have heq := congrFun (SobolevSpace.iteratedPartialDeriv_congr_perm_smooth hf hp) x
  have h := hb h hh hh1 a x
  rw [hp.length_eq, iteratedCoordinateDerivative_eq_atlas, heq, abs_of_pos hh] at h
  exact h

theorem iteratedPartialDeriv_constant_word (β : List (Fin n)) (c : ℝ) :
    PDE.iteratedPartialDeriv β (fun _ : Space n => c) =
      if β = [] then (fun _ => c) else fun _ => 0 := by
  induction β with
  | nil => rfl
  | cons i β ih =>
    simp only [List.cons_ne_nil, ↓reduceIte]
    funext x
    change PDE.partialDeriv i (PDE.iteratedPartialDeriv β (fun _ : Space n => c)) x = 0
    rw [ih]
    split_ifs <;> exact PDE.partialDeriv_const _

set_option maxHeartbeats 800000 in
theorem physicalAffinePeriodic_scaled_word_bound
    (b : Fin n) (c : ℝ) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F) (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ β : List (Fin n), β.length ≤ r → ∀ x : Space n,
        h ^ β.length * |PDE.iteratedPartialDeriv β (physicalAffinePeriodicFunction b c χ F h) x| ≤ D := by
  obtain ⟨D, hD, hb⟩ := compactPeriodic_scaled_word_bound b χ hχ hχc F hF T hT hFp r
  refine ⟨|c| + D, add_nonneg (abs_nonneg _) hD, fun h hh hh1 β hβ x => ?_⟩
  let f := phaseFamilyPullback b (fun _ => 0) (compactPeriodicFamily χ F) h
  have hf : ContDiff ℝ ∞ f := phaseFamilyPullback_contDiff b (fun _ => 0) _ contDiff_const
    ((hχ.comp contDiff_fst.fst).mul hF) h
  have hadd := congrFun (PDE.iteratedPartialDeriv_add_of_contDiff β
    (contDiff_const : ContDiff ℝ β.length (fun _ : Space n => c))
    (hf.of_le (by simp))) x
  change PDE.iteratedPartialDeriv β (physicalAffinePeriodicFunction b c χ F h) x =
    PDE.iteratedPartialDeriv β (fun _ : Space n => c) x + PDE.iteratedPartialDeriv β f x at hadd
  rw [hadd]
  calc
    _ ≤ h ^ β.length *
        (|PDE.iteratedPartialDeriv β (fun _ : Space n => c) x| + |PDE.iteratedPartialDeriv β f x|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hh.le _)
    _ ≤ |c| + D := by
      rw [mul_add]
      have hc : h ^ β.length * |PDE.iteratedPartialDeriv β (fun _ : Space n => c) x| ≤ |c| := by
        rw [iteratedPartialDeriv_constant_word]
        split_ifs with hβ0
        · subst β
          simp
        · simp only [Pi.zero_apply, abs_zero, mul_zero]
          exact abs_nonneg _
      exact add_le_add hc (hb h hh hh1 β hβ x)

set_option maxHeartbeats 1200000 in
theorem exists_physicalAffinePeriodic_jet_rows
    (b : Fin n) (c : ℝ) (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : (Space n × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hT : 0 < T) (hFp : IsFastPeriodicFamily T F) :
    ∃ D : ℕ → ℝ, (∀ r, 0 ≤ D r) ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ A : List (Fin n) → DerivLp n ∞ Set.univ,
        (∀ β, (A β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
          PDE.iteratedPartialDeriv β (physicalAffinePeriodicFunction b c χ F h)) ∧
        ∀ r : ℕ, ∀ β : List (Fin n), β.length ≤ r → h ^ β.length * ‖A β‖ ≤ D r := by
  classical
  choose D hD hb using fun r => physicalAffinePeriodic_scaled_word_bound b c χ hχ hχc F hF T hT hFp r
  refine ⟨D, hD, fun h hh hh1 => ?_⟩
  let f := physicalAffinePeriodicFunction b c χ F h
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (physicalAffinePeriodicFunction_contDiff b c χ hχ F hF h).of_le (by exact_mod_cast le_top)
  have hmem (β : List (Fin n)) : MemLp (PDE.iteratedPartialDeriv β f) ∞
      (SobolevSpace.domainMeasure n Set.univ) := by
    apply memLp_top_of_bound (PDE.contDiff_top_iteratedPartialDeriv hf β).continuous.aestronglyMeasurable
      (D β.length / h ^ β.length)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    apply (le_div_iff₀ (pow_pos hh _)).mpr
    simpa only [mul_comm] using hb β.length h hh hh1 β le_rfl x
  let A (β : List (Fin n)) : DerivLp n ∞ Set.univ := (hmem β).toLp (PDE.iteratedPartialDeriv β f)
  have hA (β) : (A β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
      PDE.iteratedPartialDeriv β f := (hmem β).coeFn_toLp
  refine ⟨A, hA, fun r β hβ => ?_⟩
  have hnorm : ‖h ^ β.length • A β‖ ≤ D r := by
    apply Lp.norm_top_le_of_ae_bound (hD r)
    filter_upwards [Lp.coeFn_smul (h ^ β.length) (A β), hA β] with x hs hx
    rw [hs]
    simp only [Pi.smul_apply]
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _), Real.norm_eq_abs]
    exact hb r h hh hh1 β hβ x
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)] using hnorm


end WeightedCalderon.Profile
