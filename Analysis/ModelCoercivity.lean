module

public import ModelEnergy

/-!
# Quantitative L2 coercivity of the actual model adjoint

This proves the compact-test estimate in source (7.5) from the actual
Lebesgue integration-by-parts commutator. The coordinate bound is the
source slab restriction h K L <= p/4. This is not yet the H2 estimate
or the variable-coefficient right inverse.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem pairing_multiplier_sq_lower_on (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (c : ℝ) (hbound : ∀ x ∈ Ω, c ^ 2 ≤ a x ^ 2) (φ : SmoothTest Ω) :
    c ^ 2 * pairing φ φ ≤ pairing (multiplier a ha φ) (multiplier a ha φ) := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_mono ((pairing_integrable φ φ).const_mul (c ^ 2))
    (pairing_integrable (multiplier a ha φ) (multiplier a ha φ))
  intro x
  change c ^ 2 * (φ x * φ x) ≤ (a x * φ x) * (a x * φ x)
  by_cases hx : x ∈ Ω
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hbound x hx)) (sq_nonneg (φ x))]
  · have hφ : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
    rw [hφ]
    norm_num

theorem axialPotential_slab_bounds (p h K L : ℝ) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (hsmall : h * K * L ≤ p / 4) (a : Fin n) (x : Space n)
    (hx : |x a| ≤ L) :
    p / 4 ≤ |axialPotential p h K a x| ∧ |axialPotential p h K a x| ≤ 3 * p / 4 := by
  have hprod : 0 ≤ h * K := mul_nonneg hh hK
  have hpert : |h * K * x a| ≤ p / 4 := by
    calc
      _ = (h * K) * |x a| := by rw [abs_mul, abs_of_nonneg hprod]
      _ ≤ (h * K) * L := mul_le_mul_of_nonneg_left hx hprod
      _ ≤ _ := hsmall
  have hboth := abs_le.mp hpert
  have hpot : axialPotential p h K a x = -p / 2 - h * K * x a := by
    simp only [axialPotential, waveCoordinate_apply]
  have hnonpos : axialPotential p h K a x ≤ 0 := by rw [hpot]; linarith
  rw [abs_of_nonpos hnonpos, hpot]
  constructor <;> linarith [hboth.1, hboth.2]

theorem actual_commutator_lower (p h K : ℝ) (hK : 0 ≤ K)
    (a b : Fin n) (hab : a ≠ b) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (hpotential : ∀ x ∈ Ω, p / 4 ≤ |axialPotential p h K a x|)
    (hp : 0 ≤ p) (φ : SmoothTest Ω) :
    (p / 2 * h * Real.sqrt K) ^ 2 * ‖toL2 φ‖ ^ 2 ≤
      pairing (((modelSymmetric (Ω := Ω) p h K a b k hk * axialSkew p h K a -
        axialSkew p h K a * modelSymmetric p h K a b k hk) :
          Module.End ℝ (SmoothTest Ω)) φ) φ := by
  rw [actual_commutator_energy p h K a b hab k hk, toL2_norm_sq]
  have hsquare : (p / 2 * h * Real.sqrt K) ^ 2 =
      4 * (h ^ 2 * K) * (p / 4) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt hK]
    ring
  rw [hsquare]
  have hlower : (p / 4) ^ 2 * pairing φ φ ≤
      pairing (axialMultiplier p h K a φ) (axialMultiplier p h K a φ) := by
    apply pairing_multiplier_sq_lower_on
    intro x hx
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ p / 4) (abs_nonneg _)).mpr (hpotential x hx)
    simpa only [sq_abs] using hs
  have hsum : (p / 4) ^ 2 * pairing φ φ ≤
      pairing (scaledAxialDerivative h a φ) (scaledAxialDerivative h a φ) +
        pairing (axialMultiplier p h K a φ) (axialMultiplier p h K a φ) :=
    hlower.trans (le_add_of_nonneg_left (pairing_self_nonneg _))
  calc
    _ = 4 * (h ^ 2 * K) * ((p / 4) ^ 2 * pairing φ φ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem model_adjoint_L2_coercivity (p h K : ℝ) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (a b : Fin n) (hab : a ≠ b) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k)
    (hpotential : ∀ x ∈ Ω, p / 4 ≤ |axialPotential p h K a x|)
    (φ : SmoothTest Ω) :
    (p / 2 * h * Real.sqrt K) * ‖toL2 φ‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ ∧
    ‖toL2 (modelSymmetric p h K a b k hk φ)‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
  let S := domainOperator (modelSymmetric (Ω := Ω) p h K a b k hk)
  let A := domainOperator (axialSkew (Ω := Ω) p h K a)
  have hlower : (p / 2 * h * Real.sqrt K) ^ 2 * ‖testEquiv Ω φ‖ ^ 2 ≤
      ⟪CommutatorEnergy.commutator S A (testEquiv Ω φ), testEquiv Ω φ⟫_ℝ := by
    rw [domain_commutator_inner]
    exact actual_commutator_lower p h K hK a b hab k hk hpotential hp φ
  have hb := CommutatorEnergy.coercivity_of_commutator_lower S A
    (modelDomainSymmetric p h K a b k hk) (axialDomainSkew p h K a)
    (p / 2 * h * Real.sqrt K) (by positivity) (testEquiv Ω φ) hlower
  dsimp only [S, A] at hb
  simp only [domainOperator_apply] at hb
  change (p / 2 * h * Real.sqrt K) * ‖toL2 φ‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ) + toL2 (axialSkew p h K a φ)‖ ∧
    ‖toL2 (modelSymmetric p h K a b k hk φ)‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ) + toL2 (axialSkew p h K a φ)‖ at hb
  simpa only [← map_add] using hb

theorem model_adjoint_L2_coercivity_slab (p h K L : ℝ)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hK : 0 ≤ K) (hsmall : h * K * L ≤ p / 4)
    (a b : Fin n) (hab : a ≠ b) (hslab : ∀ x ∈ Ω, |x a| ≤ L)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (φ : SmoothTest Ω) :
    (p / 2 * h * Real.sqrt K) * ‖toL2 φ‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ ∧
    ‖toL2 (modelSymmetric p h K a b k hk φ)‖ ≤
      ‖toL2 (modelSymmetric p h K a b k hk φ + axialSkew p h K a φ)‖ := by
  apply model_adjoint_L2_coercivity p h K hp hh hK a b hab k hk
  intro x hx
  exact (axialPotential_slab_bounds p h K L hp hh hK hsmall a x (hslab x hx)).1

end

end WeightedCalderon.CompactTest
