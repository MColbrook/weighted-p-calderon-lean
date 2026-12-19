module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Scalar periodic-cell differential equations

This develops the one-dimensional variation-of-constants construction used
at source lines 817--854. The fundamental solutions and coefficient
identities are explicit hypotheses of a reusable ODE lemma; they must be
proved for the actual Wolff cell before applying it to Proposition 3.1.
No existence, inverse-PDE, or cell-solvability conclusion is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Cell

noncomputable section

open intervalIntegral
open scoped ContDiff

/-- A definite-integral primitive, with base point zero as in the manuscript. -/
def primitive (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, f t

/-- The primitive of a continuous forcing has its actual classical derivative. -/
theorem primitive_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    HasDerivAt (primitive f) (f s) s := by
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- Smoothness of the primitive, for the actual smooth (not analytic) order. -/
theorem primitive_contDiff (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (primitive_hasDerivAt f hf.continuous s).differentiableAt, ?_⟩
  have hd : deriv (primitive f) = f :=
    funext fun s => (primitive_hasDerivAt f hf.continuous s).deriv
  rw [hd]
  exact hf

/-- The primitive is periodic exactly when the period integral vanishes.
Only the sufficient implication needs periodicity of the forcing; the
necessary implication follows by evaluating the primitive at zero and T. -/
theorem primitive_periodic_iff (f : ℝ → ℝ) (T : ℝ) (hf : Continuous f)
    (hperiodic : Function.Periodic f T) :
    Function.Periodic (primitive f) T ↔ (∫ t in (0 : ℝ)..T, f t) = 0 := by
  constructor
  · intro h
    have hzero := h 0
    simpa only [primitive, zero_add, intervalIntegral.integral_same] using hzero
  · intro hzero s
    unfold primitive
    rw [hperiodic.intervalIntegral_add_eq_add 0 s (fun a b => hf.intervalIntegrable a b)]
    simp only [zero_add, hzero, add_zero]

/-- A periodic primitive forces its continuous derivative to have mean zero. -/
theorem integral_derivative_of_periodic_zero (c f : ℝ → ℝ) (T : ℝ)
    (hc : Function.Periodic c T) (hf : Continuous f)
    (hderiv : ∀ s, HasDerivAt c (f s) s) : (∫ s in (0 : ℝ)..T, f s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hf.intervalIntegrable 0 T)]
  have h : c T = c 0 := by simpa only [zero_add] using hc 0
  rw [h, sub_self]

/-- Differentiation preserves a period when the function is differentiable. -/
theorem deriv_periodic_of_periodic (f : ℝ → ℝ) (T : ℝ)
    (hp : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro s
  have heq : (fun t => f (t + T)) = f := funext hp
  rw [← deriv_comp_add_const f T s, heq]

/-- The Wronskian of two scalar functions with their given first derivatives. -/
def wronskian (w w₁ z z₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  w s * z₁ s - w₁ s * z s

/-- A scalar second-order linear operator, with genuine real derivatives. -/
def secondOrder (A B C : ℝ → ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  A s * deriv (deriv v) s + B s * deriv v s + C s * v s

/-- First coordinate of a solution in a nondegenerate fundamental frame. -/
def coordinateOne (w w₁ z z₁ v v₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (v s * z₁ s - v₁ s * z s) / wronskian w w₁ z z₁ s

/-- Second coordinate in the same frame. -/
def coordinateTwo (w w₁ z z₁ v v₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (w s * v₁ s - w₁ s * v s) / wronskian w w₁ z z₁ s

/-- Inverting the two-by-two fundamental matrix reconstructs its value. -/
theorem coordinates_reconstruct (w w₁ z z₁ v v₁ : ℝ → ℝ) (s : ℝ)
    (hW : wronskian w w₁ z z₁ s ≠ 0) :
    coordinateOne w w₁ z z₁ v v₁ s * w s +
      coordinateTwo w w₁ z z₁ v v₁ s * z s = v s := by
  unfold coordinateOne coordinateTwo
  calc
    _ = v s * wronskian w w₁ z z₁ s / wronskian w w₁ z z₁ s := by
      unfold wronskian
      ring
    _ = v s := mul_div_cancel_right₀ _ hW

/-- Differentiating the reconstructed coordinates produces precisely the
variation-of-constants forcing coefficients. This also proves necessity of
the two moment conditions after integration over a period. -/
theorem coordinates_hasDerivAt
    (A B C F w w₁ w₂ z z₁ z₂ v v₁ v₂ : ℝ → ℝ)
    (hw : ∀ s, HasDerivAt w (w₁ s) s)
    (hw₁ : ∀ s, HasDerivAt w₁ (w₂ s) s)
    (hz : ∀ s, HasDerivAt z (z₁ s) s)
    (hz₁ : ∀ s, HasDerivAt z₁ (z₂ s) s)
    (hv : ∀ s, HasDerivAt v (v₁ s) s)
    (hv₁ : ∀ s, HasDerivAt v₁ (v₂ s) s)
    (hAw : ∀ s, A s * w₂ s + B s * w₁ s + C s * w s = 0)
    (hAz : ∀ s, A s * z₂ s + B s * z₁ s + C s * z s = 0)
    (hAv : ∀ s, A s * v₂ s + B s * v₁ s + C s * v s = F s)
    (hA : ∀ s, A s ≠ 0) (hW : ∀ s, wronskian w w₁ z z₁ s ≠ 0) :
    ∀ s, HasDerivAt (coordinateOne w w₁ z z₁ v v₁)
        (-(z s * F s) / (A s * wronskian w w₁ z z₁ s)) s ∧
      HasDerivAt (coordinateTwo w w₁ z z₁ v v₁)
        (w s * F s / (A s * wronskian w w₁ z z₁ s)) s := by
  intro s
  have hw₂ : w₂ s = -(B s * w₁ s + C s * w s) / A s := by
    apply (eq_div_iff (hA s)).mpr
    nlinarith [hAw s]
  have hz₂ : z₂ s = -(B s * z₁ s + C s * z s) / A s := by
    apply (eq_div_iff (hA s)).mpr
    nlinarith [hAz s]
  have hv₂ : v₂ s = (F s - B s * v₁ s - C s * v s) / A s := by
    apply (eq_div_iff (hA s)).mpr
    nlinarith [hAv s]
  have hDW := ((hw s).mul (hz₁ s)).sub ((hw₁ s).mul (hz s))
  have hD₁ := (((hv s).mul (hz₁ s)).sub ((hv₁ s).mul (hz s))).div hDW (hW s)
  have hD₂ := (((hw s).mul (hv₁ s)).sub ((hw₁ s).mul (hv s))).div hDW (hW s)
  change HasDerivAt (coordinateOne w w₁ z z₁ v v₁) _ s at hD₁
  change HasDerivAt (coordinateTwo w w₁ z z₁ v v₁) _ s at hD₂
  have hWs : w s * z₁ s - w₁ s * z s ≠ 0 := hW s
  constructor
  · apply hD₁.congr_deriv
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [hw₂, hz₂, hv₂]
    unfold wronskian
    generalize hDen : w s * z₁ s - w₁ s * z s = D
    have hDne : D ≠ 0 := hDen ▸ hWs
    field_simp [hA s, hDne]
    subst D
    ring
  · apply hD₂.congr_deriv
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [hw₂, hz₂, hv₂]
    unfold wronskian
    generalize hDen : w s * z₁ s - w₁ s * z s = D
    have hDne : D ≠ 0 := hDen ▸ hWs
    field_simp [hA s, hDne]
    subst D
    ring

/-- A periodic solution has both zero variation-of-constants moments.
Together with the constructive converse below, this is the scalar periodic
Fredholm range characterization, with actual derivatives and integrals. -/
theorem periodic_solution_moments
    (A B C F w w₁ w₂ z z₁ z₂ v v₁ v₂ : ℝ → ℝ) (T : ℝ)
    (hAc : Continuous A) (hFc : Continuous F)
    (hw : ∀ s, HasDerivAt w (w₁ s) s)
    (hw₁ : ∀ s, HasDerivAt w₁ (w₂ s) s)
    (hz : ∀ s, HasDerivAt z (z₁ s) s)
    (hz₁ : ∀ s, HasDerivAt z₁ (z₂ s) s)
    (hv : ∀ s, HasDerivAt v (v₁ s) s)
    (hv₁ : ∀ s, HasDerivAt v₁ (v₂ s) s)
    (hAw : ∀ s, A s * w₂ s + B s * w₁ s + C s * w s = 0)
    (hAz : ∀ s, A s * z₂ s + B s * z₁ s + C s * z s = 0)
    (hAv : ∀ s, A s * v₂ s + B s * v₁ s + C s * v s = F s)
    (hA : ∀ s, A s ≠ 0) (hW : ∀ s, wronskian w w₁ z z₁ s ≠ 0)
    (hwp : Function.Periodic w T) (hw₁p : Function.Periodic w₁ T)
    (hzp : Function.Periodic z T) (hz₁p : Function.Periodic z₁ T)
    (hvp : Function.Periodic v T) (hv₁p : Function.Periodic v₁ T) :
    (∫ s in (0 : ℝ)..T, -(z s * F s) / (A s * wronskian w w₁ z z₁ s)) = 0 ∧
      (∫ s in (0 : ℝ)..T, w s * F s / (A s * wronskian w w₁ z z₁ s)) = 0 := by
  have hcoords := coordinates_hasDerivAt A B C F w w₁ w₂ z z₁ z₂ v v₁ v₂
    hw hw₁ hz hz₁ hv hv₁ hAw hAz hAv hA hW
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hw₁c : Continuous w₁ := continuous_iff_continuousAt.mpr fun s => (hw₁ s).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt
  have hz₁c : Continuous z₁ := continuous_iff_continuousAt.mpr fun s => (hz₁ s).continuousAt
  have hWc : Continuous (wronskian w w₁ z z₁) :=
    (hwc.mul hz₁c).sub (hw₁c.mul hzc)
  have hcp₁ : Function.Periodic (coordinateOne w w₁ z z₁ v v₁) T := by
    intro s
    dsimp [coordinateOne, wronskian]
    rw [hwp s, hw₁p s, hzp s, hz₁p s, hvp s, hv₁p s]
  have hcp₂ : Function.Periodic (coordinateTwo w w₁ z z₁ v v₁) T := by
    intro s
    dsimp [coordinateTwo, wronskian]
    rw [hwp s, hw₁p s, hzp s, hz₁p s, hvp s, hv₁p s]
  constructor
  · exact integral_derivative_of_periodic_zero _ _ T hcp₁
      ((hzc.mul hFc).neg.div (hAc.mul hWc) fun s => mul_ne_zero (hA s) (hW s))
      (fun s => (hcoords s).1)
  · exact integral_derivative_of_periodic_zero _ _ T hcp₂
      ((hwc.mul hFc).div (hAc.mul hWc) fun s => mul_ne_zero (hA s) (hW s))
      (fun s => (hcoords s).2)

/-- Every homogeneous solution lies in the span of the fundamental pair.
This derives the coefficients from the solution and proves them constant
using the ordinary mean-value theorem; an ODE uniqueness axiom is not used. -/
theorem homogeneous_solution_in_span
    (A B C w w₁ w₂ z z₁ z₂ v v₁ v₂ : ℝ → ℝ)
    (hw : ∀ s, HasDerivAt w (w₁ s) s)
    (hw₁ : ∀ s, HasDerivAt w₁ (w₂ s) s)
    (hz : ∀ s, HasDerivAt z (z₁ s) s)
    (hz₁ : ∀ s, HasDerivAt z₁ (z₂ s) s)
    (hv : ∀ s, HasDerivAt v (v₁ s) s)
    (hv₁ : ∀ s, HasDerivAt v₁ (v₂ s) s)
    (hAw : ∀ s, A s * w₂ s + B s * w₁ s + C s * w s = 0)
    (hAz : ∀ s, A s * z₂ s + B s * z₁ s + C s * z s = 0)
    (hAv : ∀ s, A s * v₂ s + B s * v₁ s + C s * v s = 0)
    (hA : ∀ s, A s ≠ 0) (hW : ∀ s, wronskian w w₁ z z₁ s ≠ 0) :
    ∃ α β : ℝ, ∀ s, v s = α * w s + β * z s := by
  have hcoords := coordinates_hasDerivAt A B C (fun _ => 0) w w₁ w₂ z z₁ z₂
    v v₁ v₂ hw hw₁ hz hz₁ hv hv₁ hAw hAz hAv hA hW
  have hd₁ : ∀ s, HasDerivAt (coordinateOne w w₁ z z₁ v v₁) 0 s := by
    intro s
    simpa only [mul_zero, neg_zero, zero_div] using (hcoords s).1
  have hd₂ : ∀ s, HasDerivAt (coordinateTwo w w₁ z z₁ v v₁) 0 s := by
    intro s
    simpa only [mul_zero, zero_div] using (hcoords s).2
  have hconst₁ (s : ℝ) : coordinateOne w w₁ z z₁ v v₁ s =
      coordinateOne w w₁ z z₁ v v₁ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd₁ t).differentiableAt)
      (fun t => (hd₁ t).deriv) s 0
  have hconst₂ (s : ℝ) : coordinateTwo w w₁ z z₁ v v₁ s =
      coordinateTwo w w₁ z z₁ v v₁ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd₂ t).differentiableAt)
      (fun t => (hd₂ t).deriv) s 0
  refine ⟨coordinateOne w w₁ z z₁ v v₁ 0, coordinateTwo w w₁ z z₁ v v₁ 0, ?_⟩
  intro s
  rw [← hconst₁ s, ← hconst₂ s]
  exact (coordinates_reconstruct w w₁ z z₁ v v₁ s (hW s)).symm

/-- The classical variation-of-constants formula solves the actual scalar
equation. The two coefficient derivatives can subsequently be supplied by
definite integrals of the forcing; no derivative of those expressions is
needed for the cancellation producing the second derivative of v. -/
theorem variation_of_constants_solves
    (A B C F w w₁ w₂ z z₁ z₂ c₁ c₂ : ℝ → ℝ)
    (hw : ∀ s, HasDerivAt w (w₁ s) s)
    (hw₁ : ∀ s, HasDerivAt w₁ (w₂ s) s)
    (hz : ∀ s, HasDerivAt z (z₁ s) s)
    (hz₁ : ∀ s, HasDerivAt z₁ (z₂ s) s)
    (hAw : ∀ s, A s * w₂ s + B s * w₁ s + C s * w s = 0)
    (hAz : ∀ s, A s * z₂ s + B s * z₁ s + C s * z s = 0)
    (hA : ∀ s, A s ≠ 0)
    (hW : ∀ s, wronskian w w₁ z z₁ s ≠ 0)
    (hc₁ : ∀ s, HasDerivAt c₁
      (-(z s * F s) / (A s * wronskian w w₁ z z₁ s)) s)
    (hc₂ : ∀ s, HasDerivAt c₂
      (w s * F s / (A s * wronskian w w₁ z z₁ s)) s) :
    ∀ s, secondOrder A B C (fun t => c₁ t * w t + c₂ t * z t) s = F s := by
  let v : ℝ → ℝ := fun t => c₁ t * w t + c₂ t * z t
  have hdv : ∀ s, HasDerivAt v (c₁ s * w₁ s + c₂ s * z₁ s) s := by
    intro s
    have h := ((hc₁ s).mul (hw s)).add ((hc₂ s).mul (hz s))
    apply h.congr_deriv
    ring
  have hderiv : deriv v = fun s => c₁ s * w₁ s + c₂ s * z₁ s :=
    funext fun s => (hdv s).deriv
  intro s
  change secondOrder A B C v s = F s
  unfold secondOrder
  rw [hderiv]
  have h₂ := ((hc₁ s).mul (hw₁ s)).add ((hc₂ s).mul (hz₁ s))
  change HasDerivAt (fun t => c₁ t * w₁ t + c₂ t * z₁ t) _ s at h₂
  rw [h₂.deriv]
  change A s * _ + B s * _ + C s * (c₁ s * w s + c₂ s * z s) = F s
  calc
    _ = c₁ s * (A s * w₂ s + B s * w₁ s + C s * w s) +
        c₂ s * (A s * z₂ s + B s * z₁ s + C s * z s) +
        F s * (A s * wronskian w w₁ z z₁ s /
          (A s * wronskian w w₁ z z₁ s)) := by
            unfold wronskian
            ring
    _ = F s := by
      rw [hAw s, hAz s, div_self (mul_ne_zero (hA s) (hW s))]
      ring

/-- A zero pair of period moments constructs a genuine periodic solution by
two definite integrals. These moments are exactly the Fredholm conditions
after inserting the Wolff weighted-Wronskian identity. -/
theorem exists_periodic_solution_of_moments
    (A B C F w w₁ w₂ z z₁ z₂ : ℝ → ℝ) (T : ℝ)
    (hAc : Continuous A) (hFc : Continuous F)
    (hw : ∀ s, HasDerivAt w (w₁ s) s)
    (hw₁ : ∀ s, HasDerivAt w₁ (w₂ s) s)
    (hz : ∀ s, HasDerivAt z (z₁ s) s)
    (hz₁ : ∀ s, HasDerivAt z₁ (z₂ s) s)
    (hAw : ∀ s, A s * w₂ s + B s * w₁ s + C s * w s = 0)
    (hAz : ∀ s, A s * z₂ s + B s * z₁ s + C s * z s = 0)
    (hA : ∀ s, A s ≠ 0)
    (hW : ∀ s, wronskian w w₁ z z₁ s ≠ 0)
    (hAp : Function.Periodic A T) (hFp : Function.Periodic F T)
    (hwp : Function.Periodic w T) (hw₁p : Function.Periodic w₁ T)
    (hzp : Function.Periodic z T) (hz₁p : Function.Periodic z₁ T)
    (hm₁ : (∫ s in (0 : ℝ)..T,
      -(z s * F s) / (A s * wronskian w w₁ z z₁ s)) = 0)
    (hm₂ : (∫ s in (0 : ℝ)..T,
      w s * F s / (A s * wronskian w w₁ z z₁ s)) = 0) :
    ∃ v : ℝ → ℝ, Function.Periodic v T ∧ ∀ s, secondOrder A B C v s = F s := by
  let f₁ : ℝ → ℝ := fun s => -(z s * F s) /
    (A s * wronskian w w₁ z z₁ s)
  let f₂ : ℝ → ℝ := fun s => w s * F s /
    (A s * wronskian w w₁ z z₁ s)
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hw₁c : Continuous w₁ := continuous_iff_continuousAt.mpr fun s => (hw₁ s).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt
  have hz₁c : Continuous z₁ := continuous_iff_continuousAt.mpr fun s => (hz₁ s).continuousAt
  have hWc : Continuous (wronskian w w₁ z z₁) :=
    (hwc.mul hz₁c).sub (hw₁c.mul hzc)
  have hf₁ : Continuous f₁ :=
    (hzc.mul hFc).neg.div (hAc.mul hWc) fun s => mul_ne_zero (hA s) (hW s)
  have hf₂ : Continuous f₂ :=
    (hwc.mul hFc).div (hAc.mul hWc) fun s => mul_ne_zero (hA s) (hW s)
  have hf₁p : Function.Periodic f₁ T := by
    intro s
    dsimp [f₁, wronskian]
    rw [hAp s, hFp s, hwp s, hw₁p s, hzp s, hz₁p s]
  have hf₂p : Function.Periodic f₂ T := by
    intro s
    dsimp [f₂, wronskian]
    rw [hAp s, hFp s, hwp s, hw₁p s, hzp s, hz₁p s]
  have hc₁p := (primitive_periodic_iff f₁ T hf₁ hf₁p).mpr hm₁
  have hc₂p := (primitive_periodic_iff f₂ T hf₂ hf₂p).mpr hm₂
  refine ⟨fun s => primitive f₁ s * w s + primitive f₂ s * z s, ?_, ?_⟩
  · intro s
    change primitive f₁ (s + T) * w (s + T) + primitive f₂ (s + T) * z (s + T) =
      primitive f₁ s * w s + primitive f₂ s * z s
    rw [hc₁p s, hc₂p s, hwp s, hzp s]
  · exact variation_of_constants_solves A B C F w w₁ w₂ z z₁ z₂
      (primitive f₁) (primitive f₂) hw hw₁ hz hz₁ hAw hAz hA hW
      (primitive_hasDerivAt f₁ hf₁) (primitive_hasDerivAt f₂ hf₂)

end

end WeightedCalderon.Cell
