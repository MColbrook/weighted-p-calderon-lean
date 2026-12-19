module

public import TameSmoothDerivativeProducts
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Actual chain rule with separate spatial and value coordinates

The coefficient is a genuine function of (Y,z), with ordinary Frechet
derivatives. Its spatial derivative after substitution z=z(Y) splits
into the literal Y derivative and all z derivatives times Dz.
Mixed coefficient words and their smoothness are actual definitions
and theorems, not assumed chain-rule data.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ}

def productCoordinateDirection (i : Fin n ⊕ Fin l) : (ℝ^n) × (ℝ^l) :=
  match i with
  | Sum.inl j => (EuclideanSpace.single j 1, 0)
  | Sum.inr j => (0, EuclideanSpace.single j 1)

def coefficientPartial (i : Fin n ⊕ Fin l)
    (C : (ℝ^n) × (ℝ^l) → ℝ) (x : (ℝ^n) × (ℝ^l)) : ℝ :=
  fderiv ℝ C x (productCoordinateDirection i)

def coefficientWord (w : List (Fin n ⊕ Fin l))
    (C : (ℝ^n) × (ℝ^l) → ℝ) : (ℝ^n) × (ℝ^l) → ℝ :=
  match w with
  | [] => C
  | i :: w => coefficientPartial i (coefficientWord w C)

theorem real_clm_pair_coordinate_expansion
    (L : ((ℝ^n) × (ℝ^l)) →L[ℝ] ℝ) (u : ℝ^n) (v : ℝ^l) :
    L (u,v) = L (u,0) +
      ∑ j : Fin l, L (0, EuclideanSpace.single j 1) * v j := by
  have hvec : v = ∑ j : Fin l, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  let inj : ℝ^l →L[ℝ] (ℝ^n) × (ℝ^l) := ContinuousLinearMap.inr ℝ (ℝ^n) (ℝ^l)
  have hsum : inj v = ∑ j : Fin l, v j • ((0 : ℝ^n), EuclideanSpace.single j 1) := by
    calc
      inj v = inj (∑ j : Fin l, v j • EuclideanSpace.single j 1) := congrArg inj hvec
      _ = _ := by rw [map_sum]; simp only [map_smul]; rfl
  have hv : (u,v) = (u,0) +
      ∑ j : Fin l, v j • ((0 : ℝ^n), EuclideanSpace.single j 1) := by
    rw [← hsum]
    simp [inj]
  rw [hv, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, smul_eq_mul]
  ring

theorem coefficientPartial_contDiff
    {C : (ℝ^n) × (ℝ^l) → ℝ} (hC : ContDiff ℝ ∞ C) (i : Fin n ⊕ Fin l) :
    ContDiff ℝ ∞ (coefficientPartial i C) := by
  exact (hC.fderiv_right (by simp)).clm_apply contDiff_const

theorem coefficientWord_contDiff
    {C : (ℝ^n) × (ℝ^l) → ℝ} (hC : ContDiff ℝ ∞ C)
    (w : List (Fin n ⊕ Fin l)) : ContDiff ℝ ∞ (coefficientWord w C) := by
  induction w with
  | nil => exact hC
  | cons i w ih => exact coefficientPartial_contDiff ih i

theorem partialDeriv_coefficient_substitution
    (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : Differentiable ℝ C)
    (z : ℝ^n → ℝ^l) (hz : Differentiable ℝ z) (i : Fin n) (x : ℝ^n) :
    PDE.partialDeriv i (fun Y => C (Y,z Y)) x =
      coefficientPartial (Sum.inl i) C (x,z x) +
        ∑ j : Fin l, coefficientPartial (Sum.inr j) C (x,z x) *
          PDE.partialDeriv i (fun Y => z Y j) x := by
  have hpair : HasFDerivAt (fun Y => (Y,z Y))
      ((ContinuousLinearMap.id ℝ (ℝ^n)).prod (fderiv ℝ z x)) x :=
    (hasFDerivAt_id x).prodMk (hz x).hasFDerivAt
  have hcomp := (hC (x,z x)).hasFDerivAt.comp x hpair
  have hder := hcomp.fderiv
  simp only [Function.comp_def] at hder
  unfold PDE.partialDeriv
  rw [hder]
  change (fderiv ℝ C (x,z x))
      (EuclideanSpace.single i 1, fderiv ℝ z x (EuclideanSpace.single i 1)) = _
  rw [real_clm_pair_coordinate_expansion]
  change coefficientPartial (Sum.inl i) C (x,z x) +
      ∑ j : Fin l, coefficientPartial (Sum.inr j) C (x,z x) *
        PDE.partialDeriv i z x j = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [PDE.partialDeriv_apply i j (hz x)]
  rfl

theorem coefficientWord_substitution_contDiff
    {C : (ℝ^n) × (ℝ^l) → ℝ} (hC : ContDiff ℝ ∞ C)
    {z : ℝ^n → ℝ^l} (hz : ContDiff ℝ ∞ z) (w : List (Fin n ⊕ Fin l)) :
    ContDiff ℝ ∞ (fun Y => coefficientWord w C (Y,z Y)) :=
  (coefficientWord_contDiff hC w).comp (contDiff_id.prodMk hz)


end

end WeightedCalderon.Nonlinear
