module

public import PeriodicScalarFamilyBounds
public import LeadingTransformedTensor
public import WeightedDivergencePerturbation

/-!
# The explicit smooth periodic coefficients of the transformed remainder

The formulas are the exact collected coefficients of the proved shifted
weighted divergence identity. All their semiclassical derivatives are
bounded on compact slow sets by genuine periodic smoothness.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def flattenedModelCoefficient (p : ℝ) (s : ℝ) : ℝ :=
  Real.sin (kappa p * s) ^ 2 + Real.cos (kappa p * s) ^ 2 / (p - 1)

theorem flattenedModelCoefficient_contDiff (p : ℝ) : ContDiff ℝ ∞ (flattenedModelCoefficient p) := by
  unfold flattenedModelCoefficient
  fun_prop

theorem flattenedModelCoefficient_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (flattenedModelCoefficient p) (flattenFastPeriod p) := by
  intro s
  have heq : kappa p * (s + flattenFastPeriod p) = kappa p * s + 2 * Real.pi := by
    unfold flattenFastPeriod
    field_simp [(kappa_pos p hp).ne']
    <;> ring
  simp only [flattenedModelCoefficient, heq, Real.sin_add_two_pi, Real.cos_add_two_pi]

def modelEntryFamily (a b : ι) (p : ℝ) (i j : ι)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ := by
  classical
  exact if i = j then (if i = a ∨ i = b then 1 else flattenedModelCoefficient p z.1.2) else 0

theorem modelEntryFamily_contDiff (a b : ι) (p : ℝ) (i j : ι) :
    ContDiff ℝ ∞ (modelEntryFamily a b p i j) := by
  classical
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a ∨ i = b
    · convert! (contDiff_const : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ => (1 : ℝ))) using 1
      funext z
      simp [modelEntryFamily, hi]
    · convert! (flattenedModelCoefficient_contDiff p).comp
        (contDiff_fst.snd : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => z.1.2)) using 1
      funext z
      simp [modelEntryFamily, hi]
  · convert! (contDiff_const : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ => (0 : ℝ))) using 1
    funext z
    simp [modelEntryFamily, hij]

theorem modelEntryFamily_periodic (a b : ι) (p : ℝ) (hp : 1 < p) (i j : ι) :
    IsFastPeriodicFamily (flattenFastPeriod p) (modelEntryFamily a b p i j) := by
  classical
  intro h x s
  simp only [modelEntryFamily]
  rw [flattenedModelCoefficient_periodic p hp s]

def remainderFirstFamily (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (i j : ι)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ := by
  classical
  exact scaledPhaseOperator b (fun _ => 0) (E i j) i z +
    ((p - 1) * (if i = a then 1 else 0)) * E i j z +
    G i z * (modelEntryFamily a b p i j z + z.2 * E i j z)

def remainderZerothFamily (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) :
    (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ :=
  fun z => ∑ i, remainderFirstFamily a b p E G i a z

def remainderDriftFamily (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (j : ι) :
    (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ :=
  fun z => (∑ i, remainderFirstFamily a b p E G i j z) + E j a z

theorem remainderFirstFamily_contDiff (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (i j : ι) :
    ContDiff ℝ ∞ (remainderFirstFamily a b p E G i j) := by
  classical
  exact ((scaledPhaseOperator_contDiff b (fun _ => 0) (E i j) contDiff_const (hE i j) i).add
    (contDiff_const.mul (hE i j))).add ((hG i).mul
      ((modelEntryFamily_contDiff a b p i j).add (contDiff_snd.mul (hE i j))))

theorem remainderFirstFamily_periodic (a b : ι) (p : ℝ) (hp : 1 < p)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) (i j : ι) :
    IsFastPeriodicFamily (flattenFastPeriod p) (remainderFirstFamily a b p E G i j) := by
  classical
  apply fastPeriodicFamily_add
  · apply fastPeriodicFamily_add
    · exact scaledPhaseOperator_periodic b (fun _ => 0) (E i j) (hE i j) _ (hEp i j) i
    · exact fastPeriodicFamily_mul _ _ _ (fun _ _ _ => rfl) (hEp i j)
  · apply fastPeriodicFamily_mul _ _ _ (hGp i)
    apply fastPeriodicFamily_add _ _ _ (modelEntryFamily_periodic a b p hp i j)
    exact fastPeriodicFamily_mul _ _ _ (fun _ _ _ => rfl) (hEp i j)

theorem remainderZerothFamily_contDiff (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) :
    ContDiff ℝ ∞ (remainderZerothFamily a b p E G) :=
  ContDiff.sum (fun i hi => remainderFirstFamily_contDiff a b p E G hE hG i a)

theorem remainderDriftFamily_contDiff (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (j : ι) :
    ContDiff ℝ ∞ (remainderDriftFamily a b p E G j) :=
  (ContDiff.sum (fun i hi => remainderFirstFamily_contDiff a b p E G hE hG i j)).add (hE j a)

def remainderCoefficientFamily (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) :
    (Unit ⊕ (ι ⊕ (ι × ι))) → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ
  | .inl _ => remainderZerothFamily a b p E G
  | .inr (.inl j) => remainderDriftFamily a b p E G j
  | .inr (.inr (i, j)) => E i j

theorem remainderCoefficientFamily_contDiff (a b : ι) (p : ℝ)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) :
    ∀ t, ContDiff ℝ ∞ (remainderCoefficientFamily a b p E G t) := by
  intro t
  rcases t with u | (j | ij)
  · exact remainderZerothFamily_contDiff a b p E G hE hG
  · exact remainderDriftFamily_contDiff a b p E G hE hG j
  · exact hE ij.1 ij.2

theorem remainderCoefficientFamily_periodic (a b : ι) (p : ℝ) (hp : 1 < p)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) :
    ∀ t, IsFastPeriodicFamily (flattenFastPeriod p) (remainderCoefficientFamily a b p E G t) := by
  intro t
  rcases t with u | (j | ij)
  · exact fastPeriodicFamily_sum _ _ (fun i => remainderFirstFamily_periodic a b p hp E G hE hEp hGp i a)
  · exact fastPeriodicFamily_add _ _ _
      (fastPeriodicFamily_sum _ _ (fun i => remainderFirstFamily_periodic a b p hp E G hE hEp hGp i j)) (hEp j a)
  · exact hEp ij.1 ij.2

theorem remainderCoefficientFamily_uniform_scaled_bounds (a b : ι) (p : ℝ) (hp : 1 < p)
    (E : ι → ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (G : ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hEp : ∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j))
    (hGp : ∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i))
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) :
    ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ∀ k : ℕ, k ≤ r → ∀ is : Fin k → ι, ∀ t, ∀ x ∈ K,
        |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
          (phaseFamilyPullback b (fun _ => 0) (remainderCoefficientFamily a b p E G t) h) x| ≤ B :=
  finite_periodicFamilies_uniform_scaled_bounds b _
    (remainderCoefficientFamily_contDiff a b p E G hE hG) _ (flattenFastPeriod_pos p hp)
    (remainderCoefficientFamily_periodic a b p hp E G hE hEp hGp) K hK

end

end WeightedCalderon.Profile
