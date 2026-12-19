module

public import CompactParameterBounds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Actual global inverse for a small perturbation of the identity

The inverse is constructed by Mathlib's kernel-checked Banach contraction
theorem (R. Mitta, K. Buzzard, A. Tucker, J. Hoelzl, Y. Kudryashov;
Mathlib.Topology.MetricSpace.Contracting, Apache-2.0). Smooth inverse
regularity reuses Homeomorph.contDiff_symm, after actual derivative
invertibility is proved. No bijectivity or inverse regularity is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Function
open scoped ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def addPerturbation (P : E → E) (x : E) : E := x + P x

theorem addPerturbation_lower_bound (P : E → E) (hP : LipschitzWith (1 / 2) P) (x y : E) :
    ‖x - y‖ ≤ 2 * ‖addPerturbation P x - addPerturbation P y‖ := by
  have hp : ‖P x - P y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hP.dist_le_mul x y
  have htri : ‖x - y‖ ≤ ‖addPerturbation P x - addPerturbation P y‖ + ‖P x - P y‖ := by
    calc
      _ = ‖(addPerturbation P x - addPerturbation P y) - (P x - P y)‖ := by
        congr 1
        unfold addPerturbation
        abel
      _ ≤ _ := norm_sub_le _ _
  linarith

theorem addPerturbation_lipschitz (P : E → E) (hP : LipschitzWith (1 / 2) P) :
    LipschitzWith 2 (addPerturbation P) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hp : ‖P x - P y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hP.dist_le_mul x y
  have heq : addPerturbation P x - addPerturbation P y = (x - y) + (P x - P y) := by
    unfold addPerturbation
    abel
  simp only [dist_eq_norm]
  change ‖addPerturbation P x - addPerturbation P y‖ ≤ (2 : ℝ) * ‖x - y‖
  rw [heq]
  have htri := norm_add_le (x - y) (P x - P y)
  nlinarith [norm_nonneg (x - y)]

theorem addPerturbation_injective (P : E → E) (hP : LipschitzWith (1 / 2) P) :
    Injective (addPerturbation P) := by
  intro x y hxy
  have hb := addPerturbation_lower_bound P hP x y
  rw [hxy, sub_self, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

theorem addPerturbation_surjective (P : E → E) (hP : LipschitzWith (1 / 2) P) :
    Surjective (addPerturbation P) := by
  intro y
  let T : E → E := fun x => y - P x
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    have heq : (y - P x) - (y - P z) = -(P x - P z) := by abel
    change dist (y - P x) (y - P z) ≤ _
    simp only [dist_eq_norm]
    rw [heq, norm_neg]
    simpa [dist_eq_norm] using hP.dist_le_mul x z
  let x := ContractingWith.fixedPoint T hT
  have hx : y - P x = x := hT.fixedPoint_isFixedPt
  exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩

def smallPerturbationEquiv (P : E → E) (hP : LipschitzWith (1 / 2) P) : E ≃ E :=
  Equiv.ofBijective (addPerturbation P) ⟨addPerturbation_injective P hP, addPerturbation_surjective P hP⟩

theorem addPerturbation_inverse_lipschitz (P : E → E) (hP : LipschitzWith (1 / 2) P)
    (inv : E → E) (hinv : RightInverse inv (addPerturbation P)) : LipschitzWith 2 inv := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := addPerturbation_lower_bound P hP (inv x) (inv y)
  simpa [hinv x, hinv y, dist_eq_norm] using hb

def smallPerturbationHomeomorph (P : E → E) (hP : LipschitzWith (1 / 2) P) : E ≃ₜ E where
  toEquiv := smallPerturbationEquiv P hP
  continuous_toFun := (addPerturbation_lipschitz P hP).continuous
  continuous_invFun := (addPerturbation_inverse_lipschitz P hP (smallPerturbationEquiv P hP).symm
    (fun x => (smallPerturbationEquiv P hP).apply_symm_apply x)).continuous

theorem smallPerturbation_derivative_injective (P : E → E) (x : E)
    (hD : ‖fderiv ℝ P x‖ ≤ (1 / 2 : ℝ)) :
    Injective ((ContinuousLinearMap.id ℝ E) + fderiv ℝ P x : E →L[ℝ] E) := by
  intro v w hvw
  let u := v - w
  have huzero : u + fderiv ℝ P x u = 0 := by
    change ((ContinuousLinearMap.id ℝ E) + fderiv ℝ P x) (v - w) = 0
    rw [map_sub, hvw, sub_self]
  have huneg : u = -(fderiv ℝ P x u) := eq_neg_of_add_eq_zero_left huzero
  have hnorm : ‖u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    calc
      _ = ‖fderiv ℝ P x u‖ := by simpa only [norm_neg] using congrArg norm huneg
      _ ≤ ‖fderiv ℝ P x‖ * ‖u‖ := (fderiv ℝ P x).le_opNorm u
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (norm_nonneg u)
  have hunorm : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact sub_eq_zero.mp (norm_eq_zero.mp hunorm)

variable [FiniteDimensional ℝ E]

def smallPerturbationDerivativeEquiv (P : E → E) (hD : ∀ x, ‖fderiv ℝ P x‖ ≤ (1 / 2 : ℝ))
    (x : E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective ((ContinuousLinearMap.id ℝ E) + fderiv ℝ P x)
    (LinearMap.ker_eq_bot.mpr (smallPerturbation_derivative_injective P x (hD x)))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (smallPerturbation_derivative_injective P x (hD x))))

theorem smallPerturbationHomeomorph_contDiff (P : E → E) (hP : LipschitzWith (1 / 2) P)
    (hPs : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (smallPerturbationHomeomorph P hP : E → E) := by
  convert! contDiff_id.add hPs using 1

theorem smallPerturbationHomeomorph_inverse_contDiff (P : E → E) (hP : LipschitzWith (1 / 2) P)
    (hPs : ContDiff ℝ ∞ P) (hD : ∀ x, ‖fderiv ℝ P x‖ ≤ (1 / 2 : ℝ)) :
    ContDiff ℝ ∞ ((smallPerturbationHomeomorph P hP).symm : E → E) := by
  apply (smallPerturbationHomeomorph P hP).contDiff_symm
    (f₀' := smallPerturbationDerivativeEquiv P hD)
  · intro x
    change HasFDerivAt (fun y => y + P y) (smallPerturbationDerivativeEquiv P hD x : E →L[ℝ] E) x
    have hd := (hasFDerivAt_id x).add ((hPs.differentiable (by simp) x).hasFDerivAt)
    simpa only [smallPerturbationDerivativeEquiv, ContinuousLinearEquiv.coe_ofBijective, Pi.add_def, id_eq] using! hd
  · exact smallPerturbationHomeomorph_contDiff P hP hPs

end

end WeightedCalderon.Profile
