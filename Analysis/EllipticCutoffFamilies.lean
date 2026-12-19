module

public import FullLinearCoefficientFamilies
public import PhysicalPeriodicGraph
public import MatrixCoefficientExtension
public import MatrixPerturbation
public import ActualLinearL2Inverse

/-!
# Uniformly elliptic global cutoff of the actual full source coefficients

The principal matrix is extended by the same smooth scalar cutoff in every
entry and the fixed floor modelEllipticityLower(p)/2 times identity. Its
ellipticity is proved by the actual finite matrix perturbation estimate.
The zeroth and first coefficients use the same literal full source family.
All physical classical derivative rows are constructed in L-infinity with
one uniform bound at each finite order.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff

variable {n : ℕ}

def fullLinearExtensionConstant (p : ℝ) : FullLinearCoefficientIndex n → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (i,j)) => if i = j then modelEllipticityLower p / 2 else 0

def fullLinearExtensionFamily (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) (t : FullLinearCoefficientIndex n)
    (z : (Space n × ℝ) × ℝ) : ℝ :=
  fullLinearCoefficientFamily a b p E G t z - fullLinearExtensionConstant p t

def extendedFullLinearCoefficient (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) (χ : Space n → ℝ) (h : ℝ)
    (t : FullLinearCoefficientIndex n) : Space n → ℝ :=
  physicalAffinePeriodicFunction b (fullLinearExtensionConstant p t) χ
    (fullLinearExtensionFamily a b p E G t) h

theorem fullLinearExtensionFamily_contDiff (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (t) :
    ContDiff ℝ ∞ (fullLinearExtensionFamily a b p E G t) :=
  (fullLinearCoefficientFamily_contDiff a b p E G hE hG t).sub contDiff_const

theorem fullLinearExtensionFamily_periodic (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) (t) :
    IsFastPeriodicFamily (flattenFastPeriod p) (fullLinearExtensionFamily a b p E G t) := by
  intro h x s
  exact congrArg (fun r : ℝ => r - fullLinearExtensionConstant p t)
    (fullLinearCoefficientFamily_periodic a b p hp E G hE hEp hGp t h x s)

theorem extendedFullLinearCoefficient_contDiff (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (h : ℝ) (t) :
    ContDiff ℝ ∞ (extendedFullLinearCoefficient a b p E G χ h t) :=
  physicalAffinePeriodicFunction_contDiff b _ χ hχ _ (fullLinearExtensionFamily_contDiff a b p E G hE hG t) h

theorem extendedFullLinearCoefficient_eq_of_cutoff_one (a b : Fin n) (p h : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) (χ : Space n → ℝ)
    (t : FullLinearCoefficientIndex n) (x : Space n) (hχ : χ x = 1) :
    extendedFullLinearCoefficient a b p E G χ h t x =
      phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G t) h x := by
  unfold extendedFullLinearCoefficient physicalAffinePeriodicFunction phaseFamilyPullback
    compactPeriodicFamily fullLinearExtensionFamily
  rw [hχ, one_mul]
  ring

set_option maxHeartbeats 1500000 in
theorem exists_extendedFullLinear_jet_rows (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i))
    (χ : Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ D : ℕ → ℝ, (∀ r, 0 ≤ D r) ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ A : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ Set.univ,
        (∀ t β, (A t β : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Set.univ]
          PDE.iteratedPartialDeriv β (extendedFullLinearCoefficient a b p E G χ h t)) ∧
        ∀ r : ℕ, ∀ t, ∀ β : List (Fin n), β.length ≤ r → h ^ β.length * ‖A t β‖ ≤ D r := by
  classical
  have hsingle (t : FullLinearCoefficientIndex n) := exists_physicalAffinePeriodic_jet_rows b
    (fullLinearExtensionConstant p t) χ hχ hχc (fullLinearExtensionFamily a b p E G t)
    (fullLinearExtensionFamily_contDiff a b p E G hE hG t)
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp)
    (fullLinearExtensionFamily_periodic a b p hp E G hE hEp hGp t)
  choose D hD hA using hsingle
  let B : ℕ → ℝ := fun r => ∑ t : FullLinearCoefficientIndex n, D t r
  refine ⟨B, fun r => Finset.sum_nonneg (fun t _ => hD t r), fun h hh hh1 => ?_⟩
  choose A hrep hbound using fun t => hA t h hh hh1
  refine ⟨A, hrep, fun r t β hβ => ?_⟩
  exact (hbound t r β hβ).trans (Finset.single_le_sum (fun s _ => hD s r) (Finset.mem_univ t))

set_option maxHeartbeats 1500000 in
theorem exists_extendedFullLinear_uniform_ellipticity (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (χ : Space n → ℝ) (hχc : HasCompactSupport χ) (hχ : ∀ x, 0 ≤ χ x) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ ε →
      ∀ x : Space n, ∀ ξ : Fin n → ℝ,
        (modelEllipticityLower p / 2) * ∑ i, ξ i ^ 2 ≤
          ∑ i, ∑ j, extendedFullLinearCoefficient a b p E G χ h (.inr (.inr (i,j))) x * ξ j * ξ i := by
  classical
  let κ := modelEllipticityLower p
  have hκ : 0 < κ := modelEllipticityLower_pos p hp
  obtain ⟨D, hD, hbound⟩ := finite_periodicFamilies_uniform_scaled_bounds b
    (fun ij : Fin n × Fin n => E ij.1 ij.2) (fun ij => hE ij.1 ij.2)
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp) (fun ij => hEp ij.1 ij.2)
    (tsupport χ) hχc 0
  let ε := min 1 (κ / (2 * ((n : ℝ) * D + 1)))
  have he : 0 < ε := lt_min zero_lt_one (div_pos hκ (by positivity))
  refine ⟨ε, he, min_le_left _ _, fun h hh hhε x ξ => ?_⟩
  have hh1 : h ≤ 1 := hhε.trans (min_le_left _ _)
  have hs : h * n * D ≤ κ / 2 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) * D + 1))).mp
      (hhε.trans (min_le_right _ _))
    nlinarith
  let W := fun i j : Fin n =>
    phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inr (i,j)))) h x
  have hquad : (∑ i, ∑ j, extendedFullLinearCoefficient a b p E G χ h (.inr (.inr (i,j))) x * ξ j * ξ i) =
      (1 - χ x) * (κ / 2) * (∑ i, ξ i ^ 2) + χ x * (∑ i, ∑ j, W i j * ξ j * ξ i) := by
    exact WeightedCalderon.Friedrichs.affine_matrix_quadratic_identity (χ x) (κ / 2) W ξ
  rw [hquad]
  by_cases hx : x ∈ tsupport χ
  · have hEpBound (i j : Fin n) : |phaseFamilyPullback b (fun _ => 0) (E i j) h x| ≤ D := by
      simpa only [List.ofFn_zero, List.length_nil, pow_zero, iteratedCoordinateDerivative, one_mul] using
        hbound h hh.ne' (by rwa [abs_of_pos hh]) 0 le_rfl (fun i => Fin.elim0 i) (i,j) x hx
    have hlower : ∀ s, κ ≤ flattenedModelCoefficient p s := by
      intro s
      rw [flattenedModelCoefficient_eq_product]
      exact (productModelCoefficient_bounds p (kappa p) s).1
    have hb := perturbed_diagonal_matrix_lower h a b (flattenedModelCoefficient p) κ D
      (min_le_left _ _) hlower (fun i j => phaseFamilyPullback b (fun _ => 0) (E i j) h)
      hD hh.le x hEpBound hs ξ
    have hW (i j : Fin n) : W i j = diagonalModelMatrix h a b (flattenedModelCoefficient p) i j x +
        h * phaseFamilyPullback b (fun _ => 0) (E i j) h x := by
      change phaseFamilyPullback b (fun _ => 0) (modelEntryFamily a b p i j) h x + _ = _
      rw [modelEntryFamily_pullback_eq_diagonal]
      rfl
    simp_rw [← hW] at hb
    have hm := mul_le_mul_of_nonneg_left hb (hχ x)
    nlinarith only [hm]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [hz, sub_zero, one_mul, zero_mul, add_zero, κ, le_refl]


end WeightedCalderon.Profile
