module

public import CRIntegrability
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product majorants for the CR Fourier multiplier

The coordinates of a finite dimensional Euclidean space carry the actual
Lebesgue measure, transported by Mathlib's measure-preserving `ofLp` map.
Consequently, a product of the one-dimensional majorants is integrable in
all dimensions, including all transverse parameters at once.
-/

@[expose] public section

namespace WeightedCalderon.CR

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateWeight (a b i : ι) (t : ℝ) : ℝ :=
  regularWeight t * (if i = a then |t| ^ (-1 / 2 : ℝ) else 1) *
    (if i = b then |t| ^ (-1 / 2 : ℝ) else 1)

def planeProductWeight (a b : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, coordinateWeight a b i (x i)

def coordinateDecay (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, (1 + |x i|) ^ 2

omit [Fintype ι] in
theorem coordinateWeight_nonneg (a b i : ι) (t : ℝ) :
    0 ≤ coordinateWeight a b i t := by
  unfold coordinateWeight
  have hr := le_of_lt (regularWeight_pos t)
  split_ifs <;> positivity

theorem planeProductWeight_nonneg (a b : ι) (x : EuclideanSpace ℝ ι) :
    0 ≤ planeProductWeight a b x :=
  Finset.prod_nonneg (fun _ _ => coordinateWeight_nonneg _ _ _ _)

omit [Fintype ι] in
theorem coordinateWeight_integrable (a b i : ι) (hab : a ≠ b) :
    Integrable (coordinateWeight a b i) := by
  by_cases hia : i = a
  · subst i
    convert! halfWeight_integrable using 1
    ext t
    simp [coordinateWeight, hab, halfWeight, mul_comm]
  · by_cases hib : i = b
    · subst i
      convert! halfWeight_integrable using 1
      ext t
      simp [coordinateWeight, hia, halfWeight, mul_comm]
    · convert! regularWeight_integrable using 1
      ext t
      simp [coordinateWeight, hia, hib]

theorem planeProductWeight_integrable (a b : ι) (hab : a ≠ b) :
    Integrable (planeProductWeight a b) := by
  have hp : Integrable (fun x : ι → ℝ => ∏ i, coordinateWeight a b i (x i)) :=
    Integrable.fintype_prod (fun i => coordinateWeight_integrable a b i hab)
  convert! (PiLp.volume_preserving_ofLp ι).integrable_comp_of_integrable hp using 1

omit [DecidableEq ι] in
theorem coordinateDecay_pos (x : EuclideanSpace ℝ ι) : 0 < coordinateDecay x := by
  unfold coordinateDecay
  exact Finset.prod_pos (fun _ _ => by positivity)

theorem planeProductWeight_eq (a b : ι) (x : EuclideanSpace ℝ ι) :
    planeProductWeight a b x =
      (coordinateDecay x)⁻¹ * |x a| ^ (-1 / 2 : ℝ) * |x b| ^ (-1 / 2 : ℝ) := by
  unfold planeProductWeight coordinateWeight coordinateDecay regularWeight
  simp_rw [Finset.prod_mul_distrib]
  simp [one_div, Finset.prod_inv_distrib]

omit [DecidableEq ι] in
theorem coordinateDecay_le (x : EuclideanSpace ℝ ι) :
    coordinateDecay x ≤ (1 + ‖x‖) ^ (2 * Fintype.card ι) := by
  calc
    _ ≤ ∏ _i : ι, (1 + ‖x‖) ^ 2 := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        nlinarith [abs_nonneg (x i), norm_nonneg x]
    _ = _ := by simp [← pow_mul]

omit [DecidableEq ι] in
/-- A Schwartz seminorm controls an arbitrary polynomial loss, including
the product decay needed in every transverse coordinate. -/
theorem schwartz_polynomial_bound
    (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖x‖ ^ k * ‖f x‖ * coordinateDecay x ≤ C := by
  let m := k + 2 * Fintype.card ι
  let C := (2 : ℝ) ^ m *
    (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ m 0 f)
  refine ⟨C, by dsimp [C]; positivity, fun x => ?_⟩
  have hm : 0 ≤ ‖x‖ ^ k * ‖f x‖ := by positivity
  have hc := le_of_lt (coordinateDecay_pos x)
  have hdecay := coordinateDecay_le x
  have hnorm : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by gcongr; exact le_add_of_nonneg_left (by norm_num)
  calc
    _ ≤ (1 + ‖x‖) ^ k * ‖f x‖ * (1 + ‖x‖) ^ (2 * Fintype.card ι) := by
      gcongr
    _ = (1 + ‖x‖) ^ m * ‖f x‖ := by dsimp [m]; rw [pow_add]; ring
    _ ≤ C := by
      by_cases hx : ‖x‖ ≤ 1
      · have hb := f.norm_le_seminorm ℝ x
        have hpow : (1 + ‖x‖) ^ m ≤ (2 : ℝ) ^ m := by gcongr; linarith
        dsimp [C]
        calc
          _ ≤ (2 : ℝ) ^ m * SchwartzMap.seminorm ℝ 0 0 f := mul_le_mul hpow hb (norm_nonneg _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (apply_nonneg _ _)) (by positivity)
      · have hx1 : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
        have hb := f.norm_pow_mul_le_seminorm ℝ m x
        have hpow : (1 + ‖x‖) ^ m ≤ (2 * ‖x‖) ^ m := by gcongr; linarith
        dsimp [C]
        calc
          _ ≤ (2 * ‖x‖) ^ m * ‖f x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = (2 : ℝ) ^ m * (‖x‖ ^ m * ‖f x‖) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ m * SchwartzMap.seminorm ℝ m 0 f := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (apply_nonneg _ _)) (by positivity)

end

end WeightedCalderon.CR
