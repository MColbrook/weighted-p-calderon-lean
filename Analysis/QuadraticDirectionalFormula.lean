module

public import SpatialParameterIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The literal quadratic tensor difference formula

Coefficients depend on both Y and z. The derivative in the value
direction includes both explicit quadratic factors and every actual
value derivative of the coefficient. The exact [0,1] fundamental
theorem of calculus then gives the difference formula in the appendix.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff Interval

noncomputable section

variable {n l : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance : ContinuousSMul ℝ ((ℝ^n) × (ℝ^l)) :=
  Prod.continuousSMul (M := ℝ) (X := ℝ^n) (Y := ℝ^l)
local instance : ContinuousSMul ℝ (((ℝ^n) × (ℝ^l)) × (ℝ^l)) :=
  Prod.continuousSMul (M := ℝ) (X := (ℝ^n) × (ℝ^l)) (Y := ℝ^l)

def quadraticScalarReaction
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (Y : ℝ^n) (z : ℝ^l) : ℝ :=
  ∑ i, ∑ j, z i * z j * C i j (Y,z)

def quadraticScalarDirectional
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (Y : ℝ^n) (z d : ℝ^l) : ℝ :=
  ∑ i, ∑ j, ((d i * z j + z i * d j) * C i j (Y,z) +
    z i * z j * (∑ a : Fin l, coefficientPartial (Sum.inr a) (C i j) (Y,z) * d a))

theorem quadraticScalarReaction_contDiff
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) :
    ContDiff ℝ ∞ (fun p : (ℝ^n) × (ℝ^l) => quadraticScalarReaction C p.1 p.2) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)).mul (hC i j)

theorem quadraticScalarDirectional_contDiff
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) :
    ContDiff ℝ ∞ (fun p : ((ℝ^n) × (ℝ^l)) × (ℝ^l) =>
      quadraticScalarDirectional C p.1.1 p.1.2 p.2) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have hz (a : Fin l) : ContDiff ℝ ∞
      (fun p : ((ℝ^n) × (ℝ^l)) × (ℝ^l) => p.1.2 a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_fst.snd
  have hd (a : Fin l) : ContDiff ℝ ∞
      (fun p : ((ℝ^n) × (ℝ^l)) × (ℝ^l) => p.2 a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_snd
  exact (((hd i).mul (hz j)).add ((hz i).mul (hd j))).mul ((hC i j).comp contDiff_fst) |>.add
    (((hz i).mul (hz j)).mul (ContDiff.sum (fun a _ =>
      ((coefficientPartial_contDiff (hC i j) (Sum.inr a)).comp contDiff_fst).mul (hd a))))

theorem hasDerivAt_quadraticScalarReaction_affine
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
    (Y : ℝ^n) (w d : ℝ^l) (t : ℝ) :
    HasDerivAt (fun r => quadraticScalarReaction C Y (w + r • d))
      (quadraticScalarDirectional C Y (w + t • d) d) t := by
  have hz : HasDerivAt (fun r : ℝ => w + r • d) d t := by
    simpa only [one_smul] using! ((hasDerivAt_id t).smul_const d).const_add w
  have hcoord (i : Fin l) : HasDerivAt (fun r : ℝ => (w + r • d) i) (d i) t := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w + t • d)).comp_hasDerivAt t hz
  let J : ℝ^l →L[ℝ] (ℝ^n) × (ℝ^l) := ContinuousLinearMap.inr ℝ (ℝ^n) (ℝ^l)
  have hJ := (J.hasFDerivAt (x := w + t • d)).comp_hasDerivAt t hz
  have hpair : HasDerivAt (fun r : ℝ => (Y,w + r • d)) ((0 : ℝ^n),d) t := by
    simpa only [J, Function.comp_def, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add] using! hJ.const_add (Y,(0 : ℝ^l))
  have hcoef (i j : Fin l) : HasDerivAt (fun r => C i j (Y,w + r • d))
      (∑ a : Fin l, coefficientPartial (Sum.inr a) (C i j) (Y,w + t • d) * d a) t := by
    have hh : HasDerivAt (fun r : ℝ => C i j (Y,w + r • d))
        (fderiv ℝ (C i j) (Y,w + t • d) ((0 : ℝ^n),d)) t := by
      exact ((hC i j).differentiable (by simp) (Y,w + t • d)).hasFDerivAt.comp_hasDerivAt t hpair
    have he : fderiv ℝ (C i j) (Y,w + t • d) ((0 : ℝ^n),d) =
        ∑ a : Fin l, coefficientPartial (Sum.inr a) (C i j) (Y,w + t • d) * d a := by
      have hexp := real_clm_pair_coordinate_expansion (fderiv ℝ (C i j) (Y,w + t • d)) 0 d
      have hzero : (fderiv ℝ (C i j) (Y,w + t • d)) ((0 : ℝ^n),(0 : ℝ^l)) = 0 := by
        change (fderiv ℝ (C i j) (Y,w + t • d)) (0 : (ℝ^n) × (ℝ^l)) = 0
        exact map_zero _
      rw [hzero, zero_add] at hexp
      simpa only [coefficientPartial, productCoordinateDirection] using! hexp
    simpa only [Function.comp_def, he] using hh
  simpa only [quadraticScalarReaction, quadraticScalarDirectional, Pi.mul_apply] using!
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((hcoord i).mul (hcoord j)).mul (hcoef i j)))

theorem quadraticScalarReaction_sub_eq_integral
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
    (Y : ℝ^n) (z w : ℝ^l) :
    quadraticScalarReaction C Y z - quadraticScalarReaction C Y w =
      ∫ t in (0 : ℝ)..1, quadraticScalarDirectional C Y (w + t • (z - w)) (z - w) := by
  have hmap : Continuous (fun t : ℝ => ((Y,w + t • (z - w)),z - w)) := by
    fun_prop
  have hdir : Continuous (fun t : ℝ =>
      quadraticScalarDirectional C Y (w + t • (z - w)) (z - w)) :=
    by simpa only [Function.comp_def] using!
      (quadraticScalarDirectional_contDiff C hC).continuous.comp hmap
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_quadraticScalarReaction_affine C hC Y w (z - w) t)
    (hdir.intervalIntegrable (0 : ℝ) 1)
  simp only [one_smul, zero_smul, add_zero] at he
  rw [show w + (z - w) = z by abel] at he
  exact he.symm


end

end WeightedCalderon.Nonlinear
