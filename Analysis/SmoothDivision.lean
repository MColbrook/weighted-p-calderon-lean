module

public import ParametricSmooth
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Smooth division by the small parameter via the fundamental theorem

These are actual integral remainders for smooth functions, not assumed
Taylor-coefficient bridges. They retain joint smoothness in every other
parameter and will be used to cancel successive residual coefficients.
The proof reuses Mathlib's kernel-checked vector-valued fundamental theorem
and the proved parameter integral smoothness theorem in ParametricSmooth.
-/

@[expose] public section

namespace WeightedCalderon.Approximation

open Set MeasureTheory
open scoped ContDiff

noncomputable section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def partialParameter (F : E × ℝ → G) (z : E × ℝ) : G :=
  fderiv ℝ F z (0, 1)

theorem partialParameter_contDiff (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialParameter F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

def smoothDivide (F : E × ℝ → G) (z : E × ℝ) : G :=
  ∫ t in (0 : ℝ)..1, partialParameter F (z.1, t * z.2)

theorem smoothDivide_contDiff [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (smoothDivide F) := by
  have hi : ContDiff ℝ ∞ (fun z : (E × ℝ) × ℝ => partialParameter F (z.1.1, z.2 * z.1.2)) :=
    (partialParameter_contDiff F hF).comp (contDiff_fst.fst.prodMk
      (contDiff_snd.mul contDiff_fst.snd))
  exact Parametric.contDiff_intervalIntegral _ hi 0 1

theorem scaled_segment_hasDerivAt (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (x : E) (h t : ℝ) :
    HasDerivAt (fun r => F (x, r * h)) (h • partialParameter F (x, t * h)) t := by
  have hpair : HasDerivAt (fun r : ℝ => (x, r * h)) (0, h) t := by
    convert! (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).mul_const h) using 1
    simp
  have hd := (hF.differentiable (by simp) (x, t * h)).hasFDerivAt.comp_hasDerivAt t hpair
  convert! hd using 1
  unfold partialParameter
  rw [show ((0 : E), h) = h • ((0 : E), (1 : ℝ)) by ext <;> simp, map_smul]

/-- Exact fundamental-theorem factorization, valid even at h=0. -/
theorem smoothDivide_factor [CompleteSpace G] (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (x : E) (h : ℝ) :
    F (x, h) - F (x, 0) = h • smoothDivide F (x, h) := by
  have hint : IntervalIntegrable (fun t => h • partialParameter F (x, t * h)) volume 0 1 :=
    (((partialParameter_contDiff F hF).continuous.comp
      (continuous_const.prodMk (continuous_id.mul_const h))).const_smul h).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => scaled_segment_hasDerivAt F hF x h t) hint
  simpa only [one_mul, zero_mul, intervalIntegral.integral_smul, smoothDivide] using hFTC.symm

theorem smoothDivide_zero [CompleteSpace G] (F : E × ℝ → G) (x : E) :
    smoothDivide F (x, 0) = partialParameter F (x, 0) := by
  simp [smoothDivide]

/-- A zero constant coefficient gives genuine smooth divisibility by h,
jointly in every other parameter. -/
theorem exists_smooth_factor [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) (hzero : ∀ x, F (x, 0) = 0) :
    ∃ R : E × ℝ → G, ContDiff ℝ ∞ R ∧ ∀ x h, F (x, h) = h • R (x, h) := by
  refine ⟨smoothDivide F, smoothDivide_contDiff F hF, fun x h => ?_⟩
  simpa only [hzero x, sub_zero] using smoothDivide_factor F hF x h

theorem partialParameter_add (F H : E × ℝ → G)
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (z : E × ℝ) :
    partialParameter (fun y => F y + H y) z = partialParameter F z + partialParameter H z := by
  have hd : fderiv ℝ (fun y => F y + H y) z = fderiv ℝ F z + fderiv ℝ H z := by
    convert! ((hF.differentiable (by simp) z).hasFDerivAt.add
      (hH.differentiable (by simp) z).hasFDerivAt).fderiv using 1
  unfold partialParameter
  rw [hd]
  rfl

theorem smoothDivide_add [CompleteSpace G] (F H : E × ℝ → G)
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) :
    smoothDivide (fun z => F z + H z) = fun z => smoothDivide F z + smoothDivide H z := by
  funext z
  unfold smoothDivide
  simp_rw [partialParameter_add F H hF hH]
  exact intervalIntegral.integral_add
    (((partialParameter_contDiff F hF).continuous.comp
      (continuous_const.prodMk (continuous_id.mul_const z.2))).intervalIntegrable _ _)
    (((partialParameter_contDiff H hH).continuous.comp
      (continuous_const.prodMk (continuous_id.mul_const z.2))).intervalIntegrable _ _)

/-- Division removes an actual factor h exactly, including at the origin.
The origin identity is derived from the genuine product derivative. -/
theorem smoothDivide_parameter_smul [CompleteSpace G] (H : E × ℝ → G)
    (hH : ContDiff ℝ ∞ H) : smoothDivide (fun z => z.2 • H z) = H := by
  funext z
  rcases z with ⟨x, h⟩
  have hP : ContDiff ℝ ∞ (fun z : E × ℝ => z.2 • H z) := contDiff_snd.smul hH
  by_cases hh : h = 0
  · subst h
    rw [smoothDivide_zero]
    unfold partialParameter
    have hd := ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x := (x, (0 : ℝ)))).smul
      (hH.differentiable (by simp) (x, 0)).hasFDerivAt
    have hv := congrArg (fun L : E × ℝ →L[ℝ] G => L (0, 1)) hd.fderiv
    convert! hv using 1 <;> simp
  · have heq : h • smoothDivide (fun z => z.2 • H z) (x, h) = h • H (x, h) := by
      simpa only [zero_smul, sub_zero] using
        (smoothDivide_factor (fun z => z.2 • H z) hP x h).symm
    calc
      _ = h⁻¹ • (h • smoothDivide (fun z => z.2 • H z) (x, h)) := by
        rw [smul_smul, inv_mul_cancel₀ hh, one_smul]
      _ = h⁻¹ • (h • H (x, h)) := congrArg (fun y : G => h⁻¹ • y) heq
      _ = H (x, h) := by rw [smul_smul, inv_mul_cancel₀ hh, one_smul]

def iteratedDivide (F : E × ℝ → G) : ℕ → E × ℝ → G
  | 0 => F
  | n + 1 => smoothDivide (iteratedDivide F n)

def smoothCoefficient (F : E × ℝ → G) (n : ℕ) (x : E) : G :=
  iteratedDivide F n (x, 0)

theorem iteratedDivide_contDiff [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDivide F n) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact smoothDivide_contDiff _ ih

theorem smoothCoefficient_contDiff [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (smoothCoefficient F n) :=
  (iteratedDivide_contDiff F hF n).comp (contDiff_id.prodMk contDiff_const)

theorem iteratedDivide_add [ProperSpace E] [CompleteSpace G] (F H : E × ℝ → G)
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (n : ℕ) :
    iteratedDivide (fun z => F z + H z) n =
      fun z => iteratedDivide F n z + iteratedDivide H n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change smoothDivide (iteratedDivide (fun z => F z + H z) n) = _
    rw [ih, smoothDivide_add _ _ (iteratedDivide_contDiff F hF n) (iteratedDivide_contDiff H hH n)]
    rfl

theorem iteratedDivide_parameter_pow_smul [ProperSpace E] [CompleteSpace G]
    (H : E × ℝ → G) (hH : ContDiff ℝ ∞ H) (n k : ℕ) (hnk : n ≤ k) :
    iteratedDivide (fun z => z.2 ^ k • H z) n = fun z => z.2 ^ (k - n) • H z := by
  induction n with
  | zero => simp [iteratedDivide]
  | succ n ih =>
    change smoothDivide (iteratedDivide (fun z => z.2 ^ k • H z) n) = _
    rw [ih (by omega)]
    have hp : k - n = (k - (n + 1)) + 1 := by omega
    have heq : (fun z : E × ℝ => z.2 ^ (k - n) • H z) =
        (fun z : E × ℝ => z.2 • (z.2 ^ (k - (n + 1)) • H z)) := by
      funext z
      rw [hp, pow_succ, smul_smul]
      congr 1
      ring
    rw [heq]
    exact smoothDivide_parameter_smul (fun z => z.2 ^ (k - (n + 1)) • H z)
      ((contDiff_snd.pow _).smul hH)

/-- A lower coefficient of a genuine h^k perturbation vanishes. -/
theorem smoothCoefficient_parameter_pow_smul_lt [ProperSpace E] [CompleteSpace G]
    (H : E × ℝ → G) (hH : ContDiff ℝ ∞ H) (n k : ℕ) (hnk : n < k) (x : E) :
    smoothCoefficient (fun z => z.2 ^ k • H z) n x = 0 := by
  unfold smoothCoefficient
  rw [iteratedDivide_parameter_pow_smul H hH n k (le_of_lt hnk)]
  change (0 : ℝ) ^ (k - n) • H (x, 0) = 0
  rw [zero_pow (by omega : k - n ≠ 0), zero_smul]

/-- The first affected coefficient of an actual h^k perturbation is its
literal leading value at h=0. -/
theorem smoothCoefficient_parameter_pow_smul_self [ProperSpace E] [CompleteSpace G]
    (H : E × ℝ → G) (hH : ContDiff ℝ ∞ H) (k : ℕ) (x : E) :
    smoothCoefficient (fun z => z.2 ^ k • H z) k x = H (x, 0) := by
  unfold smoothCoefficient
  rw [iteratedDivide_parameter_pow_smul H hH k k le_rfl]
  simp

/-- A true finite-order expansion with a jointly smooth integral
remainder, proved for every order without any analyticity assumption. -/
theorem smooth_taylor_expansion [ProperSpace E] [CompleteSpace G]
    (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : E) (h : ℝ) :
    F (x, h) = (∑ j ∈ Finset.range n, h ^ j • smoothCoefficient F j x) +
      h ^ n • iteratedDivide F n (x, h) := by
  induction n with
  | zero => simp [iteratedDivide]
  | succ n ih =>
    have hfac : iteratedDivide F n (x, h) = smoothCoefficient F n x +
        h • iteratedDivide F (n + 1) (x, h) := by
      have hd := smoothDivide_factor (iteratedDivide F n) (iteratedDivide_contDiff F hF n) x h
      simpa only [smoothCoefficient, iteratedDivide, add_comm] using (sub_eq_iff_eq_add).mp hd
    calc
      _ = (∑ j ∈ Finset.range n, h ^ j • smoothCoefficient F j x) +
          h ^ n • iteratedDivide F n (x, h) := ih
      _ = (∑ j ∈ Finset.range n, h ^ j • smoothCoefficient F j x) +
          h ^ n • (smoothCoefficient F n x + h • iteratedDivide F (n + 1) (x, h)) := by rw [hfac]
      _ = ((∑ j ∈ Finset.range n, h ^ j • smoothCoefficient F j x) +
          h ^ n • smoothCoefficient F n x) + h ^ (n + 1) • iteratedDivide F (n + 1) (x, h) := by
        rw [smul_add, smul_smul, pow_succ]
        abel
      _ = _ := by rw [Finset.sum_range_succ]

end

end WeightedCalderon.Approximation
