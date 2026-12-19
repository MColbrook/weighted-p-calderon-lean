/-
Copyright (c) 2026 Cătălin I. Cârstea and Lauri Oksanen.
Released under the BSD 3-Clause License; see ports/LICENSE.OpenAICalderon.
Adapted from the overlap argument in Proof/CalderonPatch/LocalToGlobalPoincare.lean,
OpenAICalderon commit 606ebcb3305a1780744151f8455e6ab81243e8fc.
Adaptation by Codex AI: finite measures of the two
sets suffice, so the actual ambient measure may be Lebesgue measure on R^n.
-/
module

public import Mathlib

/-! Actual squared-integral anchoring across an overlap of positive measure.
The local mean-subtracted and already anchored inequalities are displayed
inputs of this measure-theoretic propagation lemma. Their actual ball
Poincare and exterior-zero instantiations are separate; no weighted PDE
anchoring theorem is assumed by this module. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.AnchoredOverlap

open MeasureTheory Filter Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem sq_add_le_twice (a b : ℝ) : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

private theorem integrableOn_sq_sub_const {u : X → ℝ} {V : Set X}
    (hVfinite : μ V ≠ ⊤) (hu : AEMeasurable u μ)
    (hu₂ : Integrable (fun x => (u x)^2) μ) (c : ℝ) :
    IntegrableOn (fun x => (u x - c)^2) V μ := by
  letI : IsFiniteMeasure (μ.restrict V) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hVfinite⟩
  refine ((hu₂.integrableOn.add (integrable_const ((-c)^2))).const_mul (2 : ℝ)).mono'
    (((hu.sub aemeasurable_const).pow_const _).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
  exact sq_add_le_twice _ _

private theorem integral_sq_le_twice {a b : X → ℝ} {V : Set X} (hV : MeasurableSet V)
    (ha : IntegrableOn (fun x => (a x)^2) V μ) (hb : IntegrableOn (fun x => (b x)^2) V μ)
    {f : X → ℝ} (hEq : EqOn f (a + b) V) :
    (∫ x in V, (f x)^2 ∂μ) ≤
      2 * ((∫ x in V, (a x)^2 ∂μ) + ∫ x in V, (b x)^2 ∂μ) := by
  rw [← integral_add ha hb, ← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((ha.add hb).const_mul 2)
  filter_upwards [ae_restrict_mem hV] with x hx
  rw [hEq hx, Pi.add_apply]
  exact sq_add_le_twice _ _

 theorem integral_sq_le_of_positive_overlap
    {V W : Set X} (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hVfinite : μ V ≠ ⊤) (hWfinite : μ W ≠ ⊤)
    (hOverlap : 0 < μ (V ∩ W)) (C₁ C₂ : ℝ) :
    ∃ B : ℝ, ∀ (u : X → ℝ) (e c : ℝ),
      AEMeasurable u μ → Integrable (fun x => (u x)^2) μ →
      (∫ x in V, (u x - c)^2 ∂μ) ≤ C₁ * e →
      (∫ x in W, (u x)^2 ∂μ) ≤ C₂ * e →
      (∫ x in V, (u x)^2 ∂μ) ≤ B * e := by
  let O := V ∩ W
  have hOm : MeasurableSet O := hV.inter hW
  have hOfinite : μ O ≠ ⊤ :=
    ne_top_of_le_ne_top hVfinite (measure_mono inter_subset_left)
  have hm : 0 < μ.real O := ENNReal.toReal_pos hOverlap.ne' hOfinite
  let D := 2 * (C₁ + C₂) / μ.real O
  refine ⟨2 * (C₁ + μ.real V * D), fun u e c hu hu₂ hc hwu => ?_⟩
  have hp := integrableOn_sq_sub_const hVfinite hu hu₂ c
  have h₁ : (∫ x in O, (u x - c)^2 ∂μ) ≤ C₁ * e :=
    (setIntegral_mono_set hp (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall inter_subset_left)).trans hc
  have h₂ : (∫ x in O, (u x)^2 ∂μ) ≤ C₂ * e :=
    (setIntegral_mono_set hu₂.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall inter_subset_right)).trans hwu
  have hC : c^2 ≤ D * e := by
    have ha := integral_sq_le_twice hOm (a := u) (b := fun x => -(u x - c))
      hu₂.integrableOn (by simpa only [neg_sq] using hp.mono_set inter_subset_left)
      (f := fun _ => c) (by intro x _; change c = u x + -(u x - c); ring)
    simp only [setIntegral_const, smul_eq_mul, neg_sq] at ha
    have hh : c^2 * μ.real O ≤ 2 * (C₁ + C₂) * e := by linarith
    exact ((le_div_iff₀ hm).mpr hh).trans_eq (by unfold D; ring)
  letI : IsFiniteMeasure (μ.restrict V) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hVfinite⟩
  have h := integral_sq_le_twice hV (a := fun x => u x - c) (b := fun _ => c)
    hp (integrable_const _ : IntegrableOn (fun _ => c^2) V μ)
    (f := u) (by intro x _; change u x = u x - c + c; ring)
  simp only [setIntegral_const, smul_eq_mul] at h
  calc
    _ ≤ 2 * ((∫ x in V, (u x - c)^2 ∂μ) + μ.real V * c^2) := h
    _ ≤ 2 * (C₁ * e + μ.real V * (D * e)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hc (mul_le_mul_of_nonneg_left hC measureReal_nonneg)) (by norm_num)
    _ = _ := by ring

end WeightedCalderon.AnchoredOverlap

end
