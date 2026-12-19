module

public import SobolevFluxDivergence
public import NormalizedFluxLocality

/-!
# The actual graph shifted divergence in compact-test weak form

This uses the weak-derivative graph identities of PDEAtlas, commit
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0. All products with
compact tests are proved integrable. The unknown flux need not have a
classical derivative or avoid its critical set.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace

variable {n k : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}

theorem wholeHk_functionPairing_integrable (U : WholeHk n k) (φ : SmoothTest Ω) :
    Integrable (fun x : Space n => baseRepresentative U x * φ x) volume := by
  let φ0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) :=
    ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport, by simp⟩
  have hw := (U.property (baseIndex n k)).integrable_mul_testFunction φ0 (subset_univ _)
  simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ, baseRepresentative, φ0] using hw

theorem wholeHk_functionPairing_add (U V : WholeHk n k) (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative (U + V)) φ =
      functionPairing (baseRepresentative U) φ + functionPairing (baseRepresentative V) φ := by
  have ha := baseRepresentative_add_ae U V
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at ha
  calc
    _ = ∫ x : Space n, baseRepresentative U x * φ x + baseRepresentative V x * φ x := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx]
      ring
    _ = _ := integral_add (wholeHk_functionPairing_integrable U φ)
      (wholeHk_functionPairing_integrable V φ)

theorem wholeHk_functionPairing_smul (c : ℝ) (U : WholeHk n k) (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative (c • U)) φ =
      c * functionPairing (baseRepresentative U) φ := by
  have hs := baseRepresentative_smul_ae c U
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hs
  calc
    _ = ∫ x : Space n, c * (baseRepresentative U x * φ x) := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx]
      ring
    _ = _ := integral_const_mul _ _

theorem wholeHk_functionPairing_sum {ι : Type*} [Fintype ι]
    (V : ι → WholeHk n k) (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative (∑ i, V i)) φ =
      ∑ i, functionPairing (baseRepresentative (V i)) φ := by
  classical
  have hs := baseRepresentative_sum_ae V
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hs
  calc
    _ = ∫ x : Space n, ∑ i, baseRepresentative (V i) x * φ x := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx, Finset.sum_mul]
    _ = _ := integral_finsetSum Finset.univ (fun i _ => wholeHk_functionPairing_integrable (V i) φ)
theorem wholeHk_functionPairing_partialDeriv (i : Fin n)
    (U : WholeHk n (k + 1)) (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative U)
      (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ) =
        -functionPairing (baseRepresentative (partialDerivCLM i U)) φ := by
  let φ0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) :=
    ⟨(φ : Space n → ℝ), φ.contDiff, φ.hasCompactSupport, by simp⟩
  have hw := (U.property.hasWeakDerivativeOn_first (Nat.succ_pos k) i).integral_identity
    φ0 (subset_univ _)
  unfold functionPairing
  rw [baseRepresentative_partialDerivCLM]
  simpa only [baseRepresentative,
    SobolevSpace.domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv, List.length_cons,
    List.length_nil, Nat.zero_add, pow_one, neg_one_mul, derivative_apply,
    PDE.partialDeriv, EuclideanSpace.basisFun_apply, φ0] using hw

theorem shiftedSobolevDivergence_pairing (p : ℝ) (axis : Fin n)
    (V : Fin n → WholeHk n (k + 1)) (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative (shiftedSobolevDivergenceCLM p axis V)) φ =
      -(∑ i : Fin n, functionPairing (baseRepresentative (V i))
        (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) φ)) +
          (p - 1) * functionPairing (baseRepresentative (V axis)) φ := by
  rw [shiftedSobolevDivergenceCLM_apply, wholeHk_functionPairing_add,
    wholeHk_functionPairing_sum, wholeHk_functionPairing_smul, baseRepresentative_lowerOrderCLM]
  simp_rw [← neg_eq_iff_eq_neg.mpr (wholeHk_functionPairing_partialDeriv _ _ φ)]
  rw [Finset.sum_neg_distrib]

theorem normalizedSobolevDivergence_pairing (p : ℝ) (axis : Fin n)
    (b : WholeTop n k) (V : Fin n → WholeHk n (k + 1))
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (hb : ∀ᵐ x ∂volume, x ∈ Ω → baseRepresentative b x = (q x)⁻¹)
    (φ : SmoothTest Ω) :
    functionPairing (baseRepresentative (normalizedSobolevDivergenceCLM p axis b V)) φ =
      functionPairing (baseRepresentative (shiftedSobolevDivergenceCLM p axis V))
        (multiplier (fun x => (q x)⁻¹) (hq.inv hqn) φ) := by
  have hm := wkMultiplication_base_ae k b (shiftedSobolevDivergenceCLM p axis V)
  apply integral_congr_ae
  filter_upwards [hm, hb] with x hm hb
  change baseRepresentative (wkMultiplication k b (shiftedSobolevDivergenceCLM p axis V)) x * φ x = _
  rw [hm, multiplier_apply]
  by_cases hx : x ∈ Ω
  · rw [hb hx]
    ring
  · have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht))
    rw [hφ]
    ring


set_option maxHeartbeats 800000 in
theorem normalizedSobolevDivergence_flux_pairing (p : ℝ) (axis : Fin n)
    (b : WholeTop n k) (V : Fin n → WholeHk n (k + 1))
    (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (hb : ∀ᵐ x ∂volume, x ∈ Ω → baseRepresentative b x = (q x)⁻¹)
    (F : Space n → Space n)
    (hF : ∀ᵐ x ∂volume, x ∈ Ω → ∀ i : Fin n, baseRepresentative (V i) x = F x i)
    (φ : SmoothTest Ω) :
    Integrable (normalizedVectorFluxTestIntegrand p 1 axis q F φ) volume ∧
      (∫ x : Space n, normalizedVectorFluxTestIntegrand p 1 axis q F φ x) =
        functionPairing (baseRepresentative (normalizedSobolevDivergenceCLM p axis b V)) φ := by
  classical
  let ψ : SmoothTest Ω := multiplier (fun x => (q x)⁻¹) (hq.inv hqn) φ
  have hψfun : (ψ : Space n → ℝ) = fun x => φ x / q x := by
    funext x
    simp only [ψ, multiplier_apply, div_eq_mul_inv]
    ring
  let R (i : Fin n) : SmoothTest Ω :=
    (-1 : ℝ) • derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ +
      (if i = axis then p - 1 else 0) • ψ
  have hDzero (i : Fin n) (y : Space n) :
      coordinateDerivative i (fun _ : Space n => (1 : ℝ)) y = 0 := by
    unfold coordinateDerivative
    have hd : HasFDerivAt (fun _ : Space n => (1 : ℝ)) (0 : Space n →L[ℝ] ℝ) y :=
      hasFDerivAt_const (1 : ℝ) y
    rw [hd.fderiv]
    rfl
  have hpoint (x : Space n) : normalizedVectorFluxTestIntegrand p 1 axis q F φ x =
      ∑ i : Fin n, F x i * R i x := by
    have hid := normalizedFlux_quotient_test_identity p 1 axis (fun _ : Space n => (1 : ℝ))
      (ψ : Space n → ℝ) contDiff_const ψ.contDiff x (F x) one_ne_zero
    have hψvalue (x : Space n) : ψ x = φ x / q x := congrFun hψfun x
    unfold normalizedVectorFluxTestIntegrand
    rw [← hψfun, ← hψvalue]
    simp only [one_smul, div_one, normalizedWeakDrift, hDzero, mul_zero, zero_add,
      one_mul] at hid
    simpa only [one_smul, R, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, derivative_apply, coordinateDerivative] using! hid
  have heq : normalizedVectorFluxTestIntegrand p 1 axis q F φ =ᵐ[volume]
      (fun x => ∑ i : Fin n, baseRepresentative (V i) x * R i x) := by
    filter_upwards [hF] with x hx
    rw [hpoint]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hΩ : x ∈ Ω
    · rw [hx hΩ i]
    · have hR : R i x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hΩ ((R i).tsupport_subset ht))
      simp only [hR, mul_zero]
  have hterms (i : Fin n) := wholeHk_functionPairing_integrable (V i) (R i)
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hterms i)
  refine ⟨hsum.congr heq.symm, ?_⟩
  have hterm (i : Fin n) : functionPairing (baseRepresentative (V i)) (R i) =
      -functionPairing (baseRepresentative (V i))
        (derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ) +
          (if i = axis then p - 1 else 0) * functionPairing (baseRepresentative (V i)) ψ := by
    have hL := wholeHk_functionPairing_integrable (V i)
      ((-1 : ℝ) • derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ)
    have hR := wholeHk_functionPairing_integrable (V i)
      ((if i = axis then p - 1 else 0) • ψ)
    have hadd : functionPairing (baseRepresentative (V i)) (R i) =
        functionPairing (baseRepresentative (V i))
          ((-1 : ℝ) • derivative (EuclideanSpace.basisFun (Fin n) ℝ i) ψ) +
        functionPairing (baseRepresentative (V i)) ((if i = axis then p - 1 else 0) • ψ) := by
      unfold functionPairing R
      simp only [FunLike.coe_add, Pi.add_apply, mul_add]
      exact integral_add hL hR
    rw [hadd, functionPairing_smul_right, functionPairing_smul_right]
    ring
  calc
    _ = ∫ x : Space n, ∑ i : Fin n, baseRepresentative (V i) x * R i x := integral_congr_ae heq
    _ = ∑ i : Fin n, functionPairing (baseRepresentative (V i)) (R i) :=
      integral_finsetSum _ (fun i _ => hterms i)
    _ = _ := by
      rw [normalizedSobolevDivergence_pairing p axis b V q hq hqn hb φ]
      change _ = functionPairing (baseRepresentative (shiftedSobolevDivergenceCLM p axis V)) ψ
      rw [shiftedSobolevDivergence_pairing]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib, Finset.sum_neg_distrib]

end WeightedCalderon.Nonlinear
