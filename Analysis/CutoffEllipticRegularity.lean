module

public import LocalizedDistributional

/-!
# Actual cutoff H1 regularity from an L2 distributional equation

The localized equation is obtained by testing with χφ and the proved
classical product rules. Its forcing is explicitly built from actual L2
fields and actual L∞ coefficient/cutoff jets. The theorem does not assume
any derivative of u. Coefficients here are a genuine globally uniformly
elliptic W1-infinity matrix; constructing such a matrix from local smooth
coefficients and tracking parameter-dependent constants are distinct steps.
Author: Codex AI. Imported convolution, Lp,
weak derivatives and compactness: PDEAtlas Team and Mathlib, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

/-- A literal local formal-adjoint test identity; no Sobolev regularity
of the unknown is encoded in this predicate. -/
def IsLocallyL2DistributionalSolution (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin n → Fin n → Coefficient n) (u f : L2Row n) (F : Fin n → L2Row n) : Prop :=
  ∀ φ : GlobalTest n, tsupport φ.1.toFun ⊆ Ω →
    ⟪u, adjointTest A φ⟫_ℝ = -⟪f, testJetLp φ []⟫_ℝ +
      ∑ i, ⟪F i, testJetLp φ [i]⟫_ℝ

/-- Multiplication by a compact smooth cutoff produces the actual global
L2 distributional equation, with explicitly computed L2 forcing. -/
theorem cutoff_isL2DistributionalSolution
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → Coefficient n) (u f : L2Row n) (F : Fin n → L2Row n)
    (hdist : IsLocallyL2DistributionalSolution Ω A u f F)
    (χ : GlobalTest n) (hχ : tsupport χ.1.toFun ⊆ Ω) :
    IsL2DistributionalSolution A (testJetTop χ [] • u)
      (cutoffForcing A χ u f F) (cutoffFlux A χ u F) := by
  intro φ
  have hsupport : tsupport (productTest χ φ).1.toFun ⊆ Ω :=
    (tsupport_mul_subset_left (f := χ.1.toFun) (g := φ.1.toFun)).trans hχ
  have h := hdist (productTest χ φ) hsupport
  rw [inner_product_adjoint, testJetLp_product_base] at h
  simp only [testJetLp_product_first, inner_add_right, ← inner_lpSMul_left_eq_right,
    Finset.sum_add_distrib] at h
  simp only [cutoffForcing, cutoffFlux, inner_add_left, inner_sub_left,
    sum_inner, Finset.sum_sub_distrib]
  linarith

/-- Every compact smooth localization of an actual L2 distributional
solution has an actual global H1 representative. The original L2 input
has no derivative hypothesis. -/
theorem exists_H1_cutoff_of_locally_distributional_elliptic
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j, coefficientBase (A i j) x * ξ j * ξ i)
    (u f : L2Row n) (F : Fin n → L2Row n)
    (hdist : IsLocallyL2DistributionalSolution Ω A u f F)
    (χ : GlobalTest n) (hχ : tsupport χ.1.toFun ⊆ Ω) :
    ∃ U : H¹(ℝ^n), wkpCoordinateCLM (baseIndex n 1) U = testJetTop χ [] • u := by
  let uRep : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ.1.toFun x * u x
  have hu : MemLp (u : EuclideanSpace ℝ (Fin n) → ℝ) 2 volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using Lp.memLp u
  have hmem : MemLp uRep 2 volume := (χ.1.memLp_top (μ := volume)).fun_mul hu
  have hcompact : HasCompactSupport uRep := χ.1.hasCompactSupport.mul_right
  have hAE : (testJetTop χ [] • u : L2Row n) =ᵐ[domainMeasure n univ] uRep := by
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ []) u,
      testJetTop_ae χ []] with x hm hx
    simpa only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul, hx, PDE.iteratedPartialDeriv, uRep] using hm
  exact exists_H1_of_distributional_elliptic A hc hell (testJetTop χ [] • u)
    (cutoffForcing A χ u f F) (cutoffFlux A χ u F)
    (cutoff_isL2DistributionalSolution A u f F hdist χ hχ) hmem hcompact hAE

end WeightedCalderon.Friedrichs
