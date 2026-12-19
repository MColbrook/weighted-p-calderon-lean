module

public import GaugeProof
public import TransformedFlux

/-!
# Conformality from the actual Frechet tensor and actual gradient chain rule

This discharges the rank-one substitution in manuscript lines 2430-2443.
The hypothesis is the literal DJ pushforward with source gradient D* a;
no rank-one matrix identity or conformality conclusion is assumed. The
positive scalar is displayed exactly. The cancellation argument adapts
GaugeProof's already checked algebra (attributed by the manuscript to
Lin and Lin, Proposition 3.2), using the actual flux derivative and Mathlib
adjoints. This remains pointwise algebra, not boundary Cauchy uniqueness,
existence of a local isometry, or elimination of the physical gauge.
Author: Codex AI.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem actual_fluxDerivative_pushforward_conformal (p γ₁ γ₂ q : ℝ)
    (hp : 1 < p) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hq : 0 < q)
    (D : E →L[ℝ] E) (a : E) (ha : a ≠ 0) (hb : D.adjoint a ≠ 0)
    (h : ∀ v : E, fluxDerivative p γ₁ a v =
      q • D (fluxDerivative p γ₂ (D.adjoint a) (D.adjoint v))) :
    0 < (γ₁ * ‖a‖ ^ (p - 2)) / (q * (γ₂ * ‖D.adjoint a‖ ^ (p - 2))) ∧
      ∀ v : E, D (D.adjoint v) =
        ((γ₁ * ‖a‖ ^ (p - 2)) / (q * (γ₂ * ‖D.adjoint a‖ ^ (p - 2)))) • v := by
  let b := D.adjoint a
  let c₁ := γ₁ * ‖a‖ ^ (p - 2)
  let c₂ := γ₂ * ‖b‖ ^ (p - 2)
  let μ := c₁ / (q * c₂)
  have hc₁ : 0 < c₁ := mul_pos hγ₁ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _)
  have hc₂ : 0 < c₂ := mul_pos hγ₂ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb) _)
  have hqc : 0 < q * c₂ := mul_pos hq hc₂
  have hμ : 0 < μ := div_pos hc₁ hqc
  have hp₁ : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hnb : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hbackground := h a
  change fluxDerivative p γ₁ a a = q • D (fluxDerivative p γ₂ b b) at hbackground
  rw [fluxDerivative_apply, fluxDerivative_apply,
    linearizedAction_background p γ₁ a ha, linearizedAction_background p γ₂ b hb] at hbackground
  change (p - 1) • (c₁ • a) = q • D ((p - 1) • (c₂ • b)) at hbackground
  simp only [map_smul, smul_smul] at hbackground
  have hβ : q * ((p - 1) * c₂) ≠ 0 := mul_ne_zero hq.ne' (mul_ne_zero hp₁ hc₂.ne')
  have hDa : D b = μ • a := by
    calc
      D b = (q * ((p - 1) * c₂))⁻¹ • ((q * ((p - 1) * c₂)) • D b) := by
        rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
      _ = (q * ((p - 1) * c₂))⁻¹ • (((p - 1) * c₁) • a) :=
        congrArg (fun z : E ↦ (q * ((p - 1) * c₂))⁻¹ • z) hbackground.symm
      _ = μ • a := by
        rw [smul_smul]
        congr 1
        dsimp only [μ]
        field_simp [hq.ne', hp₁, hc₂.ne']
        <;> ring
  have hnorm : ‖b‖ ^ 2 = μ * ‖a‖ ^ 2 := by
    calc
      _ = ⟪b, D.adjoint a⟫_ℝ := by change ‖b‖ ^ 2 = ⟪b,b⟫_ℝ; rw [real_inner_self_eq_norm_sq]
      _ = ⟪D b, a⟫_ℝ := D.adjoint_inner_right b a
      _ = _ := by rw [hDa, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hinner (v : E) : ⟪b, D.adjoint v⟫_ℝ = μ * ⟪a,v⟫_ℝ := by
    rw [D.adjoint_inner_right, hDa, real_inner_smul_left]
  have hterm (v : E) :
      ((p - 2) * ⟪b, D.adjoint v⟫_ℝ / ‖b‖ ^ 2) • D b =
        μ • (((p - 2) * ⟪a,v⟫_ℝ / ‖a‖ ^ 2) • a) := by
    rw [hinner, hnorm, hDa, smul_smul, smul_smul]
    congr 1
    field_simp [hμ.ne', hna]
    <;> ring
  have hratio : (q * c₂)⁻¹ * c₁ = μ := by dsimp only [μ]; ring
  refine ⟨hμ, fun v ↦ ?_⟩
  have hs : c₁ • (v + ((p - 2) * ⟪a,v⟫_ℝ / ‖a‖ ^ 2) • a) =
      (q * c₂) • (D (D.adjoint v) +
        ((p - 2) * ⟪b,D.adjoint v⟫_ℝ / ‖b‖ ^ 2) • D b) := by
    simpa only [fluxDerivative_apply, linearizedAction, map_smul, map_add, smul_smul] using h v
  have hs' := congrArg (fun z : E ↦ (q * c₂)⁻¹ • z) hs
  simp only [smul_smul, inv_mul_cancel₀ hqc.ne', one_smul] at hs'
  rw [hratio, smul_add, hterm] at hs'
  exact (add_right_cancel hs').symm

end WeightedCalderon.ConductivityMetric
