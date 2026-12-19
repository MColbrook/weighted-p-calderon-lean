module

public import CorrectedCoordinates

/-!
# Actual averaged coordinate map and global O(h) closeness

The averaged map is a genuine continuous linear equivalence. Bounds use
the exact periodic leading-map deviations and actual uniform compact
slow support of the finite coefficient families. Source (5.6)--(5.7).
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

def euclideanAverageCLM (n : ℕ) (p : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  ContinuousLinearMap.id ℝ _ + (flattenScale p - 1) •
    (waveCoordinate (1 : Fin (n + 2))).smulRight (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1)

def euclideanAverageInverseCLM (n : ℕ) (p : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  ContinuousLinearMap.id ℝ _ + ((flattenScale p)⁻¹ - 1) •
    (waveCoordinate (1 : Fin (n + 2))).smulRight (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1)

theorem euclideanAverage_apply (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 2)) :
    euclideanAverageCLM n p x i = if i = 1 then flattenScale p * x 1 else x i := by
  classical
  by_cases hi : i = 1
  · subst i
    simp [euclideanAverageCLM, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    ring
  · simp [euclideanAverageCLM, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hi, Ne.symm hi]

theorem euclideanAverageInverse_apply (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 2)) :
    euclideanAverageInverseCLM n p x i = if i = 1 then (flattenScale p)⁻¹ * x 1 else x i := by
  classical
  by_cases hi : i = 1
  · subst i
    simp [euclideanAverageInverseCLM, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    ring
  · simp [euclideanAverageInverseCLM, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hi, Ne.symm hi]

def euclideanAverageLinearEquiv (n : ℕ) (p : ℝ) (hp : 1 < p) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toLinearMap := (euclideanAverageCLM n p).toLinearMap
  invFun := euclideanAverageInverseCLM n p
  left_inv x := by
    ext i
    change euclideanAverageInverseCLM n p (euclideanAverageCLM n p x) i = x i
    simp only [euclideanAverageInverse_apply, euclideanAverage_apply]
    by_cases hi : i = 1
    · subst i
      simp [euclideanAverage_apply, (flattenScale_pos p hp).ne', ← mul_assoc]
    · simp [hi, euclideanAverage_apply]
  right_inv x := by
    ext i
    change euclideanAverageCLM n p (euclideanAverageInverseCLM n p x) i = x i
    simp only [euclideanAverage_apply, euclideanAverageInverse_apply]
    by_cases hi : i = 1
    · subst i
      simp [euclideanAverageInverse_apply, (flattenScale_pos p hp).ne', ← mul_assoc]
    · simp [hi, euclideanAverageInverse_apply]

def euclideanAverageEquiv (n : ℕ) (p : ℝ) (hp : 1 < p) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (euclideanAverageLinearEquiv n p hp).toContinuousLinearEquiv

def leadingFlattenDeviationBound (p : ℝ) : ℝ :=
  abs ((p - 2) / (2 * (p - 1))) + abs ((p - 2) / (2 * p * kappa p))

theorem leadingFlattenDeviationBound_nonneg (p : ℝ) : 0 ≤ leadingFlattenDeviationBound p :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem euclideanFlatten_sub_average_eq (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlatten n p hp h x - euclideanAverageCLM n p x =
      (h * flattenShift p hp (x 1 / h)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0 +
      (h * (flattenPhase p hp (x 1 / h) - flattenScale p * (x 1 / h))) •
        EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1 := by
  classical
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanAverage_apply, EuclideanSpace.basisFun_apply]
    <;> omega
  · simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanAverage_apply, EuclideanSpace.basisFun_apply]
    <;> field_simp [hh] <;> ring
  · have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      simpa using hv
    have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
    simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanAverage_apply, EuclideanSpace.basisFun_apply, h0, h1, h0.symm, h1.symm]

theorem euclideanFlatten_average_bound (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖euclideanFlatten n p hp h x - euclideanAverageCLM n p x‖ ≤ |h| * leadingFlattenDeviationBound p := by
  rw [euclideanFlatten_sub_average_eq n p hp h hh x]
  calc
    _ ≤ ‖(h * flattenShift p hp (x 1 / h)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0‖ +
        ‖(h * (flattenPhase p hp (x 1 / h) - flattenScale p * (x 1 / h))) •
          EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1‖ := norm_add_le _ _
    _ = |h| * (|flattenShift p hp (x 1 / h)| +
        |flattenPhase p hp (x 1 / h) - flattenScale p * (x 1 / h)|) := by
      simp [norm_smul, Real.norm_eq_abs, abs_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (flattenShift_abs_le p hp _) (flattenPhase_deviation_abs_le p hp _)) (abs_nonneg h)

theorem correctedSlowMap_uniform_deviation {ι : Type} [Fintype ι] (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (hellc : HasUniformCompactSlowSupport ell) (hthetac : HasUniformCompactSlowSupport theta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ x : EuclideanSpace ℝ ι,
      ‖correctedSlowMap h a b ell theta x - x‖ ≤ |h| * B := by
  have hH := slowCorrectionFamily_contDiff a b ell theta hell htheta
  obtain ⟨B, hB, hbound⟩ := exists_uniform_norm_bound _ hH.continuous
    (slowCorrectionFamily_compact_slow_support a b ell theta hellc hthetac)
  refine ⟨B, hB, fun h hh x => ?_⟩
  have heq : correctedSlowMap h a b ell theta x - x = h • slowCorrectionFamily a b ell theta (x, h) := by
    unfold correctedSlowMap slowCoordinatePerturbation
    abel
  rw [heq, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound x h hh) (abs_nonneg h)

theorem correctedFlatten_uniform_average_bound (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (hellc : HasUniformCompactSlowSupport ell) (hthetac : HasUniformCompactSlowSupport theta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 → ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      ‖correctedFlatten n p hp h ell theta x - euclideanAverageCLM n p x‖ ≤ |h| * B := by
  obtain ⟨B, hB, hGbound⟩ := correctedSlowMap_uniform_deviation 0 1 ell theta hell htheta hellc hthetac
  refine ⟨leadingFlattenDeviationBound p + ‖euclideanAverageCLM n p‖ * B,
    add_nonneg (leadingFlattenDeviationBound_nonneg p) (mul_nonneg (norm_nonneg _) hB), ?_⟩
  intro h hh hh1 x
  let z := correctedSlowMap h 0 1 ell theta x
  have heq : correctedFlatten n p hp h ell theta x - euclideanAverageCLM n p x =
      (euclideanFlatten n p hp h z - euclideanAverageCLM n p z) + euclideanAverageCLM n p (z - x) := by
    rw [map_sub]
    change euclideanFlatten n p hp h z - euclideanAverageCLM n p x = _
    abel
  rw [heq]
  calc
    _ ≤ ‖euclideanFlatten n p hp h z - euclideanAverageCLM n p z‖ + ‖euclideanAverageCLM n p (z - x)‖ := norm_add_le _ _
    _ ≤ |h| * leadingFlattenDeviationBound p + ‖euclideanAverageCLM n p‖ * (|h| * B) :=
      add_le_add (euclideanFlatten_average_bound n p hp h hh z)
        (((euclideanAverageCLM n p).le_opNorm (z - x)).trans
          (mul_le_mul_of_nonneg_left (hGbound h hh1 x) (norm_nonneg _)))
    _ = _ := by ring

end

end WeightedCalderon.Profile
