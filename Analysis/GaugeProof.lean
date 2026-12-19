module

public import Mathlib
public import NumeralContext

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring

/-!
# Pointwise conformality algebra

This module checks the algebraic step in `weighted_p_calderon.tex`, lines
2430–2443 (the proof of Lemma `lem:physical-gauge-identity`). The mathematical
argument is attributed in the manuscript to Lin and Lin, Proposition 3.2.

The operator equation is written through its action on arbitrary vectors.
For a symmetric matrix `S`, the rank-one term has action
`((p - 2) / ⟪S e,e⟫ * ⟪S e,x⟫) • S e`. The theorem below only needs
`⟪S e,e⟫ ≠ 0`, which follows from positive definiteness and a unit vector.
It therefore proves a slightly more general algebra statement, without
assuming any PDE, diffeomorphism, or unique-continuation assertion.

Existing Lean proof infrastructure is reused from Mathlib, under its
Apache-2.0 licence. The proof was authored by an AI agent and checked
separately by Lean; mathematical attribution is not a claim of author review.
-/

@[expose] public section

namespace WeightedCalderon

open scoped InnerProductSpace

/-- The pointwise rank-one identity forces scalar action. In the paper,
`S = D Dᵀ`, `e` is a unit gradient direction, and positivity supplies `ha`.
This is the algebraic conformality step only, not the PDE gauge lemma. -/
theorem scalar_action_of_rank_one_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E → E) (e : E) (p μ : ℝ)
    (hp : 1 < p) (he : ⟪e, e⟫_ℝ = 1)
    (ha : ⟪S e, e⟫_ℝ ≠ 0)
    (h : ∀ x : E,
      S x + (((p - 2) / ⟪S e, e⟫_ℝ) * ⟪S e, x⟫_ℝ) • S e =
        μ • (x + ((p - 2) * ⟪e, x⟫_ℝ) • e)) :
    ∀ x : E, S x = μ • x := by
  have hp0 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hsum (v : E) : v + (p - 2) • v = (p - 1) • v := by
    calc
      v + (p - 2) • v = (1 + (p - 2)) • v := by
        rw [add_smul, one_smul]
      _ = (p - 1) • v := by
        congr 1
        ring
  have hcoef : ((p - 2) / ⟪S e, e⟫_ℝ) * ⟪S e, e⟫_ℝ = p - 2 :=
    div_mul_cancel₀ _ ha
  have hscaled : (p - 1) • S e = (p - 1) • (μ • e) := by
    calc
      (p - 1) • S e = S e + (p - 2) • S e := (hsum (S e)).symm
      _ = μ • (e + (p - 2) • e) := by
        simpa only [hcoef, he, mul_one] using h e
      _ = μ • ((p - 1) • e) := congrArg (fun v : E => μ • v) (hsum e)
      _ = (p - 1) • (μ • e) := smul_comm _ _ _
  have hSe : S e = μ • e := by
    calc
      S e = (p - 1)⁻¹ • ((p - 1) • S e) := by
        rw [← mul_smul, inv_mul_cancel₀ hp0, one_smul]
      _ = (p - 1)⁻¹ • ((p - 1) • (μ • e)) := congrArg _ hscaled
      _ = μ • e := by
        rw [← mul_smul, inv_mul_cancel₀ hp0, one_smul]
  have haμ : ⟪S e, e⟫_ℝ = μ := by
    rw [hSe, real_inner_smul_left, he, mul_one]
  have hμ : μ ≠ 0 := by simpa only [haμ] using ha
  intro x
  have hinner : ⟪S e, x⟫_ℝ = μ * ⟪e, x⟫_ℝ := by
    rw [hSe, real_inner_smul_left]
  have hterm :
      (((p - 2) / ⟪S e, e⟫_ℝ) * ⟪S e, x⟫_ℝ) • S e =
        μ • (((p - 2) * ⟪e, x⟫_ℝ) • e) := by
    rw [haμ, hinner, hSe, ← mul_assoc, div_mul_cancel₀ _ hμ]
    exact smul_comm _ _ _
  have hx := h x
  rw [hterm, smul_add] at hx
  exact add_right_cancel hx

/-- Positive-definite linear-operator version of the conformality algebra.
Symmetry and finite dimension may be added, as in the paper, but are not
needed for this consequence of the rank-one identity. -/
theorem scalar_linear_map_of_positive_rank_one_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →ₗ[ℝ] E) (e : E) (p μ : ℝ)
    (hp : 1 < p) (he : ⟪e, e⟫_ℝ = 1)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪S x, x⟫_ℝ)
    (h : ∀ x : E,
      S x + (((p - 2) / ⟪S e, e⟫_ℝ) * ⟪S e, x⟫_ℝ) • S e =
        μ • (x + ((p - 2) * ⟪e, x⟫_ℝ) • e)) :
    S = μ • LinearMap.id := by
  have he0 : e ≠ 0 := by
    intro hezero
    simp only [hezero, inner_zero_left] at he
    exact zero_ne_one he
  have ha : ⟪S e, e⟫_ℝ ≠ 0 := ne_of_gt (hpos e he0)
  ext x
  exact scalar_action_of_rank_one_identity S e p μ hp he ha h x

end WeightedCalderon
