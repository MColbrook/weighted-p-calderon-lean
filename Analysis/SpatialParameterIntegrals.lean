module

public import ParametricSmooth
public import VariableCoefficientChain

/-!
# Actual spatial derivatives commute with a compact parameter integral

Mixed derivatives are defined from the genuine Frechet derivative on
the spatial-time product. The exact derivative identities use the
proved parameter integral theorem and continuous-linear evaluation.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open WeightedCalderon.Parametric
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n : ℕ}

def spatialTimePartial (i : Fin n) (F : (ℝ^n) × ℝ → ℝ)
    (p : (ℝ^n) × ℝ) : ℝ :=
  partialFirst F p (EuclideanSpace.single i 1)

def spatialTimeWord : List (Fin n) → ((ℝ^n) × ℝ → ℝ) → (ℝ^n) × ℝ → ℝ
  | [], F => F
  | i :: α, F => spatialTimePartial i (spatialTimeWord α F)

theorem spatialTimePartial_contDiff (F : (ℝ^n) × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (i : Fin n) :
    ContDiff ℝ ∞ (spatialTimePartial i F) :=
  (partialFirst_contDiff F hF).clm_apply contDiff_const

theorem spatialTimeWord_contDiff (F : (ℝ^n) × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (α : List (Fin n)) :
    ContDiff ℝ ∞ (spatialTimeWord α F) := by
  induction α with
  | nil => exact hF
  | cons i α ih => exact spatialTimePartial_contDiff _ ih i

theorem spatialTimePartial_slice (F : (ℝ^n) × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (i : Fin n) (x : ℝ^n) (t : ℝ) :
    PDE.partialDeriv i (fun Y => F (Y,t)) x = spatialTimePartial i F (x,t) := by
  unfold PDE.partialDeriv
  rw [(partialFirst_hasFDerivAt F hF x t).fderiv]
  rfl

theorem spatialTimeWord_slice (F : (ℝ^n) × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (α : List (Fin n)) (t : ℝ) :
    PDE.iteratedPartialDeriv α (fun Y => F (Y,t)) =
      fun x => spatialTimeWord α F (x,t) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    change PDE.partialDeriv i (PDE.iteratedPartialDeriv α (fun Y => F (Y,t))) = _
    rw [ih]
    funext x
    exact spatialTimePartial_slice _ (spatialTimeWord_contDiff F hF α) i x t

theorem partialDeriv_intervalIntegral_spatial
    (F : (ℝ^n) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (i : Fin n) (x : ℝ^n) :
    PDE.partialDeriv i (fun Y => ∫ t in a..b, F (Y,t)) x =
      ∫ t in a..b, spatialTimePartial i F (x,t) := by
  unfold PDE.partialDeriv
  rw [(hasFDerivAt_intervalIntegral F hF a b x).fderiv]
  have hi : IntervalIntegrable (fun t => partialFirst F (x,t)) volume a b :=
    ((partialFirst_contDiff F hF).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  exact ContinuousLinearMap.intervalIntegral_apply hi (EuclideanSpace.single i 1)

theorem iteratedPartialDeriv_intervalIntegral_spatial
    (F : (ℝ^n) × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (α : List (Fin n)) :
    PDE.iteratedPartialDeriv α (fun Y => ∫ t in a..b, F (Y,t)) =
      fun x => ∫ t in a..b, spatialTimeWord α F (x,t) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    change PDE.partialDeriv i
      (PDE.iteratedPartialDeriv α (fun Y => ∫ t in a..b, F (Y,t))) = _
    rw [ih]
    funext x
    exact partialDeriv_intervalIntegral_spatial _ (spatialTimeWord_contDiff F hF α) a b i x


end

end WeightedCalderon.Nonlinear
