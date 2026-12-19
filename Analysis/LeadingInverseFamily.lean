module

public import CoordinateAverage

/-!
# Actual leading inverse as a linear map plus a periodic correction

The fast period is 2*pi/kappa. The decomposition is exact, with a
globally C-infinity periodic correction. It is the basis for uniform
scaled estimates for the actual corrected inverse.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def flattenFastPeriod (p : ℝ) : ℝ := 2 * Real.pi / kappa p

theorem flattenFastPeriod_pos (p : ℝ) (hp : 1 < p) : 0 < flattenFastPeriod p :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (kappa_pos p hp)

def flattenInverseDeviation (p t : ℝ) : ℝ := flattenInverse p t - t / flattenScale p

theorem flattenInverseDeviation_eq (p : ℝ) (hp : 1 < p) (t : ℝ) :
    flattenInverseDeviation p t = -(p - 2) / (4 * (p - 1)) * Real.sin (2 * kappa p * t) := by
  unfold flattenInverseDeviation flattenInverse phase
  have harg : 2 * (-(kappa p) * t) = -(2 * kappa p * t) := by ring
  rw [harg, Real.sin_neg]
  unfold flattenScale
  rw [← kappa_sq p hp]
  field_simp [(kappa_pos p hp).ne', (lt_trans zero_lt_one hp).ne']
  <;> ring

theorem flattenInverseDeviation_contDiff (p : ℝ) : ContDiff ℝ ∞ (flattenInverseDeviation p) :=
  (flattenInverse_contDiff p).sub (contDiff_id.div_const (flattenScale p))

theorem chi_flattenInverse (p : ℝ) (hp : 1 < p) (t : ℝ) :
    chi p hp (flattenInverse p t) = -(kappa p) * t := by
  unfold flattenInverse
  rw [chi_phase]

theorem flattenShift_flattenInverse (p : ℝ) (hp : 1 < p) (t : ℝ) :
    flattenShift p hp (flattenInverse p t) = (p - 2) / (2 * (p - 1)) * Real.sin (kappa p * t) ^ 2 := by
  rw [flattenShift_eq, chi_flattenInverse]
  simp only [neg_mul, Real.sin_neg, neg_sq]

theorem flattenShift_flattenInverse_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (fun t => flattenShift p hp (flattenInverse p t)) (flattenFastPeriod p) := by
  intro t
  have harg : kappa p * (t + flattenFastPeriod p) = kappa p * t + 2 * Real.pi := by
    unfold flattenFastPeriod
    field_simp [(kappa_pos p hp).ne']
    <;> ring
  simp only [flattenShift_flattenInverse]
  rw [harg, Real.sin_add_two_pi]

theorem flattenInverseDeviation_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (flattenInverseDeviation p) (flattenFastPeriod p) := by
  intro t
  have harg : 2 * kappa p * (t + flattenFastPeriod p) =
      (2 * kappa p * t + 2 * Real.pi) + 2 * Real.pi := by
    unfold flattenFastPeriod
    field_simp [(kappa_pos p hp).ne']
    <;> ring
  simp only [flattenInverseDeviation_eq p hp]
  rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]

def leadingInverseCorrection (n : ℕ) (p : ℝ) (hp : 1 < p) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (-flattenShift p hp (flattenInverse p t)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0 +
    flattenInverseDeviation p t • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1

theorem leadingInverseCorrection_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ ∞ (leadingInverseCorrection n p hp) := by
  have hfirst : ContDiff ℝ ∞ (fun t => (-flattenShift p hp (flattenInverse p t)) •
      EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0) :=
    ((flattenShift_contDiff p hp).comp (flattenInverse_contDiff p)).neg.smul contDiff_const
  have hsecond : ContDiff ℝ ∞ (fun t => flattenInverseDeviation p t •
      EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1) :=
    (flattenInverseDeviation_contDiff p).smul contDiff_const
  convert! hfirst.add hsecond using 1

theorem leadingInverseCorrection_periodic (n : ℕ) (p : ℝ) (hp : 1 < p) :
    Function.Periodic (leadingInverseCorrection n p hp) (flattenFastPeriod p) := by
  intro t
  have hfirst : flattenShift p hp (flattenInverse p (t + flattenFastPeriod p)) =
      flattenShift p hp (flattenInverse p t) := by
    convert! flattenShift_flattenInverse_periodic p hp t using 1
  have hsecond : flattenInverseDeviation p (t + flattenFastPeriod p) = flattenInverseDeviation p t := by
    convert! flattenInverseDeviation_periodic p hp t using 1
  unfold leadingInverseCorrection
  rw [hfirst, hsecond]

@[simp] theorem euclideanFlattenInverse_first (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlattenInverse n p hp h y 0 = y 0 - h * flattenShift p hp (flattenInverse p (y 1 / h)) := rfl

@[simp] theorem euclideanFlattenInverse_second (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlattenInverse n p hp h y 1 = h * flattenInverse p (y 1 / h) := rfl

@[simp] theorem euclideanFlattenInverse_transverse (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    euclideanFlattenInverse n p hp h y i.succ.succ = y i.succ.succ := rfl

theorem euclideanFlattenInverse_decomposition (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlattenInverse n p hp h y = euclideanAverageInverseCLM n p y +
      h • leadingInverseCorrection n p hp (y 1 / h) := by
  classical
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanAverageInverse_apply,
      leadingInverseCorrection, EuclideanSpace.basisFun_apply]
    <;> ring
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanAverageInverse_apply,
      leadingInverseCorrection, EuclideanSpace.basisFun_apply, flattenInverseDeviation]
    <;> field_simp [hh, (flattenScale_pos p hp).ne'] <;> ring
  · have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      simpa using hv
    have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanAverageInverse_apply,
      leadingInverseCorrection, EuclideanSpace.basisFun_apply, h0, h1, h0.symm, h1.symm]

theorem flattenInverse_period_shift (p : ℝ) (hp : 1 < p) (t : ℝ) :
    flattenInverse p (t + flattenFastPeriod p) = flattenInverse p t + profilePeriod p := by
  have heq : flattenPhase p hp (flattenInverse p (t + flattenFastPeriod p)) =
      flattenPhase p hp (flattenInverse p t + profilePeriod p) := by
    rw [flattenPhase_inverse, flattenPhase_period_shift, flattenPhase_inverse]
    rfl
  simpa only [flattenInverse_phase] using congrArg (flattenInverse p) heq

theorem periodic_comp_flattenInverse {G : Type} (p : ℝ) (hp : 1 < p)
    (f : ℝ → G) (hf : Function.Periodic f (profilePeriod p)) :
    Function.Periodic (fun t => f (flattenInverse p t)) (flattenFastPeriod p) := by
  intro t
  change f (flattenInverse p (t + flattenFastPeriod p)) = f (flattenInverse p t)
  rw [flattenInverse_period_shift p hp]
  exact hf _

end

end WeightedCalderon.Profile
