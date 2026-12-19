module

public import BoundedScalarLpMultiplier
public import CriticalLogCoefficientBounds
public import CappedWeightedLinearization

/-!
# Actual measurable coefficient classes after positive exponential weighting

A compact smooth b gives explicit positive lower and finite upper bounds
for exp(b). Its actual bounded scalar Lp multiplier constructs every
weighted L-infinity matrix entry. Literal a.e. representatives, operator
norm budgets and positive ellipticity are proved. No weighted coefficient
record or ellipticity certificate is supplied as a substitute.
Reuse: the project's actual bounded Lp multiplier, Mathlib real exponentials
and the pinned PDEAtlas actual ellipticity definition.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.LpMultiplier
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_actual_exponential_weighted_matrix {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ (g0 g1 : ℝ), 0 < g0 ∧ 0 < g1 ∧
      ∀ (α Λ : ℝ), 0 < α → 0 ≤ Λ →
      ∀ B : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j, ‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α →
      ∃ C : Fin n → Fin n → DerivLp n ∞ V,
        (∀ i j, (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          fun x => Real.exp (b x)*B i j x) ∧
        (∀ i j, ‖C i j‖ ≤ g1*Λ) ∧ AEUniformlyElliptic C (g0*α) := by
  obtain ⟨B0,B1,hB0,hB1,hbounds⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  let g0 := Real.exp (-B0)
  let g1 := Real.exp B0
  have hg0 : 0 < g0 := Real.exp_pos _
  have hg1 : 0 < g1 := Real.exp_pos _
  have hm : AEStronglyMeasurable (fun x => Real.exp (b x)) (domainMeasure n V) :=
    hb.exp.continuous.aestronglyMeasurable
  have hupper (x : EuclideanSpace ℝ (Fin n)) : |Real.exp (b x)| ≤ g1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbounds x).1)
  have hlower (x : EuclideanSpace ℝ (Fin n)) : g0 ≤ Real.exp (b x) :=
    Real.exp_le_exp.mpr (abs_le.mp (hbounds x).1).1
  refine ⟨g0,g1,hg0,hg1,?_⟩
  intro α Λ hα hΛ B hBΛ hB
  let C (i j : Fin n) : DerivLp n ∞ V :=
    boundedScalarLpMultiplier (fun x => Real.exp (b x)) hm g1 (Eventually.of_forall hupper) (B i j)
  have hC (i j : Fin n) : (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => Real.exp (b x)*B i j x := by
    simpa only [smul_eq_mul] using boundedScalarLpMultiplier_ae
      (fun x => Real.exp (b x)) hm g1 (Eventually.of_forall hupper) (B i j)
  have hCnorm i j : ‖C i j‖ ≤ g1*Λ :=
    (boundedScalarLpMultiplier_norm_le (fun x => Real.exp (b x)) hm g1 hg1.le
      (Eventually.of_forall hupper) (B i j)).trans (mul_le_mul_of_nonneg_left (hBΛ i j) hg1.le)
  refine ⟨C,hC,hCnorm,?_⟩
  refine ⟨mul_pos hg0 hα,?_⟩
  filter_upwards [hB.2,ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hC i j))] with x hx hcx
  intro ξ
  have hs : 0 ≤ ∑ i : Fin n, ξ i*ξ i := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  calc
    (g0*α)*(∑ i : Fin n, ξ i*ξ i) ≤ Real.exp (b x)*(α*(∑ i : Fin n, ξ i*ξ i)) := by
      have hh := mul_le_mul_of_nonneg_right (hlower x) (mul_nonneg hα.le hs)
      simpa only [mul_assoc] using hh
    _ ≤ Real.exp (b x)*(∑ i : Fin n,∑ j : Fin n, B i j x*ξ j*ξ i) :=
      mul_le_mul_of_nonneg_left (hx ξ) (Real.exp_pos _).le
    _ = ∑ i : Fin n,∑ j : Fin n, C i j x*ξ j*ξ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcx i j]
      ring


end WeightedCalderon.CriticalRegularity
