module

public import ActualTransformedLinearOperator
public import PeriodicSobolevMultiplier

/-!
# All coefficients of the actual full linearized operator as periodic families

The zeroth, first and principal second-order coefficients include the model
and its h correction. The divergence conversion uses the genuine scaled
spatial derivative of the principal coefficients. Smoothness, periodicity
and every finite scaled derivative cap are proved from these literal formulas.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Profile

open Set
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions

variable {n : ℕ}

abbrev FullLinearCoefficientIndex (d : ℕ) := Unit ⊕ (Fin d ⊕ (Fin d × Fin d))

def fullLinearCoefficientFamily (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) :
    FullLinearCoefficientIndex n → (Space n × ℝ) × ℝ → ℝ
  | .inl _ => fun z => p - 1 + z.2 * remainderZerothFamily a b p E G z
  | .inr (.inl j) => fun z => (if j = a then p else 0) + z.2 * remainderDriftFamily a b p E G j z
  | .inr (.inr (i,j)) => fun z => modelEntryFamily a b p i j z + z.2 * E i j z

theorem fullLinearCoefficientFamily_contDiff (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) :
    ∀ t, ContDiff ℝ ∞ (fullLinearCoefficientFamily a b p E G t) := by
  intro t
  rcases t with u | (j | ij)
  · exact contDiff_const.add (contDiff_snd.mul (remainderZerothFamily_contDiff a b p E G hE hG))
  · exact contDiff_const.add (contDiff_snd.mul (remainderDriftFamily_contDiff a b p E G hE hG j))
  · exact (modelEntryFamily_contDiff a b p ij.1 ij.2).add (contDiff_snd.mul (hE ij.1 ij.2))

theorem fullLinearCoefficientFamily_periodic (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) :
    ∀ t, IsFastPeriodicFamily (flattenFastPeriod p) (fullLinearCoefficientFamily a b p E G t) := by
  intro t
  have hR := remainderCoefficientFamily_periodic a b p hp E G hE hEp hGp
  rcases t with u | (j | ij)
  · exact fastPeriodicFamily_add _ _ _ (fun _ _ _ => rfl)
      (fastPeriodicFamily_mul _ _ _ (fun _ _ _ => rfl) (hR (.inl ())))
  · exact fastPeriodicFamily_add _ _ _ (fun _ _ _ => rfl)
      (fastPeriodicFamily_mul _ _ _ (fun _ _ _ => rfl) (hR (.inr (.inl j))))
  · exact fastPeriodicFamily_add _ _ _ (modelEntryFamily_periodic a b p hp ij.1 ij.2)
      (fastPeriodicFamily_mul _ _ _ (fun _ _ _ => rfl) (hEp ij.1 ij.2))

def fullDivergenceDriftFamily (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ) (j : Fin n)
    (z : (Space n × ℝ) × ℝ) : ℝ :=
  fullLinearCoefficientFamily a b p E G (.inr (.inl j)) z -
    ∑ i : Fin n, scaledPhaseOperator b (fun _ => 0)
      (fullLinearCoefficientFamily a b p E G (.inr (.inr (i,j)))) i z

theorem fullDivergenceDriftFamily_contDiff (a b : Fin n) (p : ℝ)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (j : Fin n) :
    ContDiff ℝ ∞ (fullDivergenceDriftFamily a b p E G j) := by
  have hF := fullLinearCoefficientFamily_contDiff a b p E G hE hG
  exact (hF _).sub (ContDiff.sum (fun i _ =>
    scaledPhaseOperator_contDiff b (fun _ => 0) _ contDiff_const (hF _) i))

theorem fullDivergenceDriftFamily_periodic (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) (j : Fin n) :
    IsFastPeriodicFamily (flattenFastPeriod p) (fullDivergenceDriftFamily a b p E G j) := by
  have hF := fullLinearCoefficientFamily_contDiff a b p E G hE hG
  have hFp := fullLinearCoefficientFamily_periodic a b p hp E G hE hEp hGp
  intro h x s
  unfold fullDivergenceDriftFamily
  dsimp only
  have heq : fullLinearCoefficientFamily a b p E G (.inr (.inl j)) ((x, s + flattenFastPeriod p), h) =
      fullLinearCoefficientFamily a b p E G (.inr (.inl j)) ((x, s), h) := hFp _ h x s
  rw [heq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact scaledPhaseOperator_periodic b (fun _ => 0) _ (hF _) _ (hFp _) i h x s

theorem fullDivergenceDriftFamily_pullback (a b : Fin n) (p h : ℝ) (hh : h ≠ 0)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (j : Fin n) (x : Space n) :
    phaseFamilyPullback b (fun _ => 0) (fullDivergenceDriftFamily a b p E G j) h x =
      phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inl j))) h x -
        h * ∑ i : Fin n, coordinateDerivative i
          (phaseFamilyPullback b (fun _ => 0) (fullLinearCoefficientFamily a b p E G (.inr (.inr (i,j)))) h) x := by
  have hF := fullLinearCoefficientFamily_contDiff a b p E G hE hG
  rw [Finset.mul_sum]
  simp_rw [scaled_coordinateDerivative_phaseFamilyPullback b (fun _ => 0) _ contDiff_const (hF _) h hh]
  rfl

theorem fullLinearCoefficientFamily_uniform_scaled_bounds (a b : Fin n) (p : ℝ) (hp : 1 < p)
    (E : Fin n → Fin n → (Space n × ℝ) × ℝ → ℝ)
    (G : Fin n → (Space n × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i))
    (K : Set (Space n)) (hK : IsCompact K) :
    ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin n,
      ∀ t : FullLinearCoefficientIndex n ⊕ Fin n, ∀ x ∈ K,
        |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
          (phaseFamilyPullback b (fun _ => 0)
            (Sum.elim (fullLinearCoefficientFamily a b p E G) (fullDivergenceDriftFamily a b p E G) t) h) x| ≤ B := by
  apply finite_periodicFamilies_uniform_scaled_bounds b _ _ _ (flattenFastPeriod_pos p hp) _ K hK
  · intro t
    rcases t with t | j
    · exact fullLinearCoefficientFamily_contDiff a b p E G hE hG t
    · exact fullDivergenceDriftFamily_contDiff a b p E G hE hG j
  · intro t
    rcases t with t | j
    · exact fullLinearCoefficientFamily_periodic a b p hp E G hE hEp hGp t
    · exact fullDivergenceDriftFamily_periodic a b p hp E G hE hG hEp hGp j


end WeightedCalderon.Profile
