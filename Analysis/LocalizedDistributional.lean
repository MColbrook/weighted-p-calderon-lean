module

public import CompactTestMultiplier

/-!
# Localization of a literal L2 distributional matrix equation

Only the test function is differentiated. The original L2 unknown need not
have a weak derivative. Both cutoff forcing terms are explicit actual L2
products of the original unknown/forcing and actual smooth bounded cutoff
jets. No H1 regularity, inverse or localization certificate is an input.
New proof assembly: Codex AI. The actual Lp,
compact-test and derivative foundations are reused with attribution from
PDEAtlas Team and Mathlib under Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

abbrev coefficientBase (A : Coefficient n) : DerivLp n ∞ univ :=
  (A : WkpAmbientOn n 1 ∞ univ) (baseIndex n 1)

abbrev coefficientDerivative (A : Coefficient n) (j : Fin n) : DerivLp n ∞ univ :=
  (A : WkpAmbientOn n 1 ∞ univ) (singleDerivIndex n j)

/-- The order-zero cutoff commutator is multiplied by u itself. -/
def cutoffCorrectionZero (A : Fin n → Fin n → Coefficient n) (χ : GlobalTest n)
    (u : L2Row n) : L2Row n :=
  ∑ i, ∑ j, (coefficientBase (A i j) • (testJetTop χ [j, i] • u) +
    coefficientDerivative (A i j) j • (testJetTop χ [i] • u))

/-- Both matrix orientations occur; symmetry is not assumed or silently used. -/
def cutoffCorrectionFlux (A : Fin n → Fin n → Coefficient n) (χ : GlobalTest n)
    (u : L2Row n) (i : Fin n) : L2Row n :=
  (∑ j, coefficientBase (A i j) • (testJetTop χ [j] • u)) +
    ∑ j, coefficientBase (A j i) • (testJetTop χ [j] • u)

/-- The actual L2 scalar forcing after multiplying the unknown by χ. -/
def cutoffForcing (A : Fin n → Fin n → Coefficient n) (χ : GlobalTest n)
    (u f : L2Row n) (F : Fin n → L2Row n) : L2Row n :=
  testJetTop χ [] • f - (∑ i, testJetTop χ [i] • F i) + cutoffCorrectionZero A χ u

/-- The actual L2 divergence forcing after multiplying the unknown by χ. -/
def cutoffFlux (A : Fin n → Fin n → Coefficient n) (χ : GlobalTest n)
    (u : L2Row n) (F : Fin n → L2Row n) (i : Fin n) : L2Row n :=
  testJetTop χ [] • F i - cutoffCorrectionFlux A χ u i

theorem inner_nested_multiplier (a b : DerivLp n ∞ univ) (u v : L2Row n) :
    ⟪u, a • (b • v)⟫_ℝ = ⟪a • (b • u), v⟫_ℝ := by
  rw [← inner_lpSMul_left_eq_right a u (b • v), ← inner_lpSMul_left_eq_right b (a • u) v,
    lpSMul_top_top_two_comm b a u]

theorem inner_product_adjoint (A : Fin n → Fin n → Coefficient n)
    (χ φ : GlobalTest n) (u : L2Row n) :
    ⟪u, adjointTest A (productTest χ φ)⟫_ℝ =
      ⟪testJetTop χ [] • u, adjointTest A φ⟫_ℝ +
        ⟪cutoffCorrectionZero A χ u, testJetLp φ []⟫_ℝ +
        ∑ i, ⟪cutoffCorrectionFlux A χ u i, testJetLp φ [i]⟫_ℝ := by
  have hbase (i j : Fin n) :
      ⟪u, coefficientBase (A i j) • (testJetTop χ [] • testJetLp φ [j, i])⟫_ℝ =
        ⟪testJetTop χ [] • u, coefficientBase (A i j) • testJetLp φ [j, i]⟫_ℝ := by
    rw [lpSMul_top_top_two_comm, ← inner_lpSMul_left_eq_right]
  have hderiv (i j : Fin n) :
      ⟪u, coefficientDerivative (A i j) j • (testJetTop χ [] • testJetLp φ [i])⟫_ℝ =
        ⟪testJetTop χ [] • u, coefficientDerivative (A i j) j • testJetLp φ [i]⟫_ℝ := by
    rw [lpSMul_top_top_two_comm, ← inner_lpSMul_left_eq_right]
  simp only [adjointTest, testJetLp_product_first, testJetLp_product_second,
    Lp.add_smul, inner_sum, inner_add_right]
  change (∑ i, ∑ j,
    (⟪u, coefficientBase (A i j) • (testJetTop χ [] • testJetLp φ [j, i])⟫_ℝ +
      ⟪u, coefficientBase (A i j) • (testJetTop χ [j] • testJetLp φ [i])⟫_ℝ +
      ⟪u, coefficientBase (A i j) • (testJetTop χ [i] • testJetLp φ [j])⟫_ℝ +
      ⟪u, coefficientBase (A i j) • (testJetTop χ [j, i] • testJetLp φ [])⟫_ℝ +
      (⟪u, coefficientDerivative (A i j) j • (testJetTop χ [] • testJetLp φ [i])⟫_ℝ +
       ⟪u, coefficientDerivative (A i j) j • (testJetTop χ [i] • testJetLp φ [])⟫_ℝ))) = _
  simp only [hbase, hderiv, inner_nested_multiplier, cutoffCorrectionZero,
    cutoffCorrectionFlux, inner_add_left, sum_inner, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦
    ⟪coefficientBase (A i j) • (testJetTop χ [i] • u), testJetLp φ [j]⟫_ℝ)]
  ring

end WeightedCalderon.Friedrichs
