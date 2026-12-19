module

public import CutoffEllipticRegularity
public import PDE.Spaces.Sobolev.Extension.Lp.ZeroExtension

/-!
# Restricted-measure integral interface for actual L2 elliptic regularity

The input is a literal compact-test equation on the original restricted
Lebesgue L2 space, including bounded first- and zeroth-order coefficients.
Zero extension is used only at L2 level; no boundary derivative or zero
Sobolev trace is presumed. All L∞ principal coefficients are actual rows
of W1-infinity graphs. The conclusion constructs the actual H1 graph of
χu. Coefficient extension and parameter-uniform bounds remain separate.
New proof assembly: Codex AI. Zero extension
and its integral formula: PDEAtlas Team, Apache-2.0, immutable pin recorded
in the accompanying port manifests.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open SobolevSpace.Extension.Lp

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem inner_zeroExtend_testJet (hΩ : MeasurableSet Ω) (u : DerivLp n 2 Ω)
    (φ : GlobalTest n) (word : List (Fin n)) :
    ⟪zeroExtendLp hΩ u, testJetLp φ word⟫_ℝ =
      ∫ x in Ω, u x * PDE.iteratedPartialDeriv word φ.1.toFun x := by
  rw [L2.inner_def]
  simp only [domainMeasure, Measure.restrict_univ]
  calc
    _ = ∫ x, zeroExtendLp hΩ u x * PDE.iteratedPartialDeriv word φ.1.toFun x := by
      apply integral_congr_ae
      have h := testJetLp_ae φ word
      simp only [domainMeasure, Measure.restrict_univ] at h
      filter_upwards [h] with x hx
      simp [RCLike.inner_apply, hx, mul_comm]
    _ = _ := integral_zeroExtendLp_mul hΩ u _

theorem inner_multiplier_zeroExtend_testJet (hΩ : MeasurableSet Ω) (u : DerivLp n 2 Ω)
    (a : DerivLp n ∞ univ) (φ : GlobalTest n) (word : List (Fin n)) :
    ⟪a • zeroExtendLp hΩ u, testJetLp φ word⟫_ℝ =
      ∫ x in Ω, a x * u x * PDE.iteratedPartialDeriv word φ.1.toFun x := by
  rw [inner_lpSMul_left_eq_right, L2.inner_def]
  simp only [domainMeasure, Measure.restrict_univ]
  calc
    _ = ∫ x, zeroExtendLp hΩ u x * (a x * PDE.iteratedPartialDeriv word φ.1.toFun x) := by
      apply integral_congr_ae
      have hφ := testJetLp_ae φ word
      have hm := Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) a (testJetLp φ word)
      simp only [domainMeasure, Measure.restrict_univ] at hφ hm
      filter_upwards [hφ, hm] with x hx hm
      simp only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul] at hm
      simp [RCLike.inner_apply, hm, hx, mul_comm]
    _ = ∫ x in Ω, u x * (a x * PDE.iteratedPartialDeriv word φ.1.toFun x) :=
      integral_zeroExtendLp_mul hΩ u _
    _ = _ := integral_congr_ae (Eventually.of_forall (fun x ↦ by ring))

/-- The actual adjoint L2 pairing is the literal sum of integrals of the
classical test derivatives, including the differentiated coefficient. -/
theorem inner_zeroExtend_adjointTest (hΩ : MeasurableSet Ω)
    (A : Fin n → Fin n → Coefficient n) (u : DerivLp n 2 Ω) (φ : GlobalTest n) :
    ⟪zeroExtendLp hΩ u, adjointTest A φ⟫_ℝ =
      ∑ i, ∑ j,
        ((∫ x in Ω, coefficientBase (A i j) x * u x * PDE.iteratedPartialDeriv [j, i] φ.1.toFun x) +
          ∫ x in Ω, coefficientDerivative (A i j) j x * u x * PDE.iteratedPartialDeriv [i] φ.1.toFun x) := by
  simp only [adjointTest, inner_sum, inner_add_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_lpSMul_left_eq_right, ← inner_lpSMul_left_eq_right,
    inner_multiplier_zeroExtend_testJet, inner_multiplier_zeroExtend_testJet]

/-- Literal integral compact-test equation for a principal divergence
operator plus arbitrary bounded lower-order formal-adjoint coefficients. -/
def HasFullIntegralEquation (hΩ : MeasurableSet Ω)
    (A : Fin n → Fin n → Coefficient n) (b : Fin n → DerivLp n ∞ univ)
    (q : DerivLp n ∞ univ) (u f : DerivLp n 2 Ω) : Prop :=
  ∀ φ : GlobalTest n, tsupport φ.1.toFun ⊆ Ω →
    (∑ i, ∑ j,
      ((∫ x in Ω, coefficientBase (A i j) x * u x * PDE.iteratedPartialDeriv [j, i] φ.1.toFun x) +
        ∫ x in Ω, coefficientDerivative (A i j) j x * u x * PDE.iteratedPartialDeriv [i] φ.1.toFun x)) +
      (∑ i, ∫ x in Ω, b i x * u x * PDE.iteratedPartialDeriv [i] φ.1.toFun x) +
      (∫ x in Ω, q x * u x * φ.1.toFun x) = ∫ x in Ω, f x * φ.1.toFun x

/-- The lower-order terms are genuine L2 forcing; no derivative of u
is used to put the equation in the proved distributional form. -/
theorem locally_distributional_of_full_integral_equation
    (hΩ : MeasurableSet Ω) (A : Fin n → Fin n → Coefficient n)
    (b : Fin n → DerivLp n ∞ univ) (q : DerivLp n ∞ univ)
    (u f : DerivLp n 2 Ω) (heq : HasFullIntegralEquation hΩ A b q u f) :
    IsLocallyL2DistributionalSolution Ω A (zeroExtendLp hΩ u)
      (q • zeroExtendLp hΩ u - zeroExtendLp hΩ f)
      (fun i ↦ -(b i • zeroExtendLp hΩ u)) := by
  intro φ hφ
  have h := heq φ hφ
  simp only [PDE.iteratedPartialDeriv] at h
  rw [inner_zeroExtend_adjointTest]
  simp only [inner_sub_left, inner_neg_left, inner_zeroExtend_testJet,
    inner_multiplier_zeroExtend_testJet, PDE.iteratedPartialDeriv, Finset.sum_neg_distrib]
  linarith

/-- Actual restricted L2 solutions of the literal integral full equation
acquire H1 after every genuine compact smooth interior cutoff. -/
theorem exists_H1_cutoff_of_full_integral_equation
    (hΩ : MeasurableSet Ω) (A : Fin n → Fin n → Coefficient n) {c : ℝ} (hc : 0 < c)
    (hell : ∀ᵐ x ∂domainMeasure n univ, ∀ ξ : Fin n → ℝ,
      c * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j, coefficientBase (A i j) x * ξ j * ξ i)
    (b : Fin n → DerivLp n ∞ univ) (q : DerivLp n ∞ univ)
    (u f : DerivLp n 2 Ω) (heq : HasFullIntegralEquation hΩ A b q u f)
    (χ : GlobalTest n) (hχ : tsupport χ.1.toFun ⊆ Ω) :
    ∃ U : H¹(ℝ^n), wkpCoordinateCLM (baseIndex n 1) U = testJetTop χ [] • zeroExtendLp hΩ u :=
  exists_H1_cutoff_of_locally_distributional_elliptic A hc hell (zeroExtendLp hΩ u)
    (q • zeroExtendLp hΩ u - zeroExtendLp hΩ f) (fun i ↦ -(b i • zeroExtendLp hΩ u))
    (locally_distributional_of_full_integral_equation hΩ A b q u f heq) χ hχ

end WeightedCalderon.Friedrichs
