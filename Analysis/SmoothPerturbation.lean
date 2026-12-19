module

public import SmoothDivision

/-!
# Actual nonlinear h-power perturbations and their leading coefficients

Every remainder is constructed by integrating the true Fréchet derivative
along a line segment. The lower-coefficient and leading-coefficient
identities are proved from that factorization and the checked smooth
division calculus. No Taylor-coefficient solvability rule is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Approximation

open Set MeasureTheory
open scoped ContDiff

noncomputable section

variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def nonlinearIntegrand (f : G → H) (U Z : E × ℝ → G) (k : ℕ)
    (z : (E × ℝ) × ℝ) : H :=
  fderiv ℝ f (U z.1 + z.2 • (z.1.2 ^ k • Z z.1)) (Z z.1)

def nonlinearRemainder (f : G → H) (U Z : E × ℝ → G) (k : ℕ) (z : E × ℝ) : H :=
  ∫ t in (0 : ℝ)..1, nonlinearIntegrand f U Z k (z, t)

theorem nonlinearIntegrand_contDiff (f : G → H) (hf : ContDiff ℝ ∞ f)
    (U Z : E × ℝ → G) (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z) (k : ℕ) :
    ContDiff ℝ ∞ (nonlinearIntegrand f U Z k) := by
  have hi : ContDiff ℝ ∞ (fun z : (E × ℝ) × ℝ => U z.1 + z.2 • (z.1.2 ^ k • Z z.1)) :=
    (hU.comp contDiff_fst).add
      (contDiff_snd.smul ((contDiff_fst.snd.pow k).smul (hZ.comp contDiff_fst)))
  exact ((hf.fderiv_right (by simp)).comp hi).clm_apply (hZ.comp contDiff_fst)

theorem nonlinearRemainder_contDiff [ProperSpace E] [CompleteSpace H]
    (f : G → H) (hf : ContDiff ℝ ∞ f) (U Z : E × ℝ → G)
    (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z) (k : ℕ) :
    ContDiff ℝ ∞ (nonlinearRemainder f U Z k) :=
  Parametric.contDiff_intervalIntegral _ (nonlinearIntegrand_contDiff f hf U Z hU hZ k) 0 1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nonlinear_segment_hasDerivAt (f : G → H) (hf : ContDiff ℝ ∞ f)
    (U Z : E × ℝ → G) (k : ℕ) (z : E × ℝ) (t : ℝ) :
    HasDerivAt (fun r => f (U z + r • (z.2 ^ k • Z z)))
      (z.2 ^ k • nonlinearIntegrand f U Z k (z, t)) t := by
  have hp : HasDerivAt (fun r : ℝ => U z + r • (z.2 ^ k • Z z)) (z.2 ^ k • Z z) t := by
    convert! (hasDerivAt_const t (U z)).add
      ((hasDerivAt_id t).smul_const (z.2 ^ k • Z z)) using 1
    simp
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp
  convert! hd using 1
  unfold nonlinearIntegrand
  rw [map_smul]

/-- Exact nonlinear perturbation factorization for every h, including 0. -/
theorem nonlinear_perturbation_factor [CompleteSpace H]
    (f : G → H) (hf : ContDiff ℝ ∞ f) (U Z : E × ℝ → G)
    (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z) (k : ℕ) (z : E × ℝ) :
    f (U z + z.2 ^ k • Z z) - f (U z) = z.2 ^ k • nonlinearRemainder f U Z k z := by
  have hi := nonlinearIntegrand_contDiff f hf U Z hU hZ k
  have hint : IntervalIntegrable (fun t => z.2 ^ k • nonlinearIntegrand f U Z k (z, t)) volume 0 1 :=
    ((hi.continuous.comp (continuous_const.prodMk continuous_id)).const_smul _).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => nonlinear_segment_hasDerivAt f hf U Z k z t) hint
  simpa only [one_smul, zero_smul, add_zero, intervalIntegral.integral_smul,
    nonlinearRemainder] using hFTC.symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nonlinearRemainder_zero [CompleteSpace H]
    (f : G → H) (U Z : E × ℝ → G) (k : ℕ) (hk : 0 < k) (x : E) :
    nonlinearRemainder f U Z k (x, 0) = fderiv ℝ f (U (x, 0)) (Z (x, 0)) := by
  simp [nonlinearRemainder, nonlinearIntegrand, zero_pow (Nat.ne_of_gt hk)]

theorem nonlinear_perturbation_eq [CompleteSpace H]
    (f : G → H) (hf : ContDiff ℝ ∞ f) (U Z : E × ℝ → G)
    (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z) (k : ℕ) :
    (fun z => f (U z + z.2 ^ k • Z z)) =
      fun z => f (U z) + z.2 ^ k • nonlinearRemainder f U Z k z := by
  funext z
  have h := (sub_eq_iff_eq_add).mp (nonlinear_perturbation_factor f hf U Z hU hZ k z)
  simpa only [add_comm] using h

/-- Actual nonlinear perturbations of order h^k leave every lower
coefficient unchanged. -/
theorem nonlinear_coefficient_unchanged [ProperSpace E] [CompleteSpace H]
    (f : G → H) (hf : ContDiff ℝ ∞ f) (U Z : E × ℝ → G)
    (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z) (n k : ℕ) (hnk : n < k) (x : E) :
    smoothCoefficient (fun z => f (U z + z.2 ^ k • Z z)) n x =
      smoothCoefficient (fun z => f (U z)) n x := by
  rw [nonlinear_perturbation_eq f hf U Z hU hZ k]
  unfold smoothCoefficient
  rw [iteratedDivide_add (fun z => f (U z))
    (fun z => z.2 ^ k • nonlinearRemainder f U Z k z) (hf.comp hU)
    ((contDiff_snd.pow k).smul (nonlinearRemainder_contDiff f hf U Z hU hZ k))]
  change smoothCoefficient (fun z => f (U z)) n x +
    smoothCoefficient (fun z => z.2 ^ k • nonlinearRemainder f U Z k z) n x = _
  rw [smoothCoefficient_parameter_pow_smul_lt _
    (nonlinearRemainder_contDiff f hf U Z hU hZ k) n k hnk x, add_zero]
  rfl

/-- The first affected nonlinear coefficient is the true linearization
at the unperturbed h=0 value, with no derivative formula assumed. -/
theorem nonlinear_coefficient_leading [ProperSpace E] [CompleteSpace H]
    (f : G → H) (hf : ContDiff ℝ ∞ f) (U Z : E × ℝ → G)
    (hU : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ Z) (k : ℕ) (hk : 0 < k) (x : E) :
    smoothCoefficient (fun z => f (U z + z.2 ^ k • Z z)) k x =
      smoothCoefficient (fun z => f (U z)) k x + fderiv ℝ f (U (x, 0)) (Z (x, 0)) := by
  rw [nonlinear_perturbation_eq f hf U Z hU hZ k]
  unfold smoothCoefficient
  rw [iteratedDivide_add (fun z => f (U z))
    (fun z => z.2 ^ k • nonlinearRemainder f U Z k z) (hf.comp hU)
    ((contDiff_snd.pow k).smul (nonlinearRemainder_contDiff f hf U Z hU hZ k))]
  change smoothCoefficient (fun z => f (U z)) k x +
    smoothCoefficient (fun z => z.2 ^ k • nonlinearRemainder f U Z k z) k x = _
  rw [smoothCoefficient_parameter_pow_smul_self _
    (nonlinearRemainder_contDiff f hf U Z hU hZ k) k x, nonlinearRemainder_zero f U Z k hk x]
  rfl

end

end WeightedCalderon.Approximation
