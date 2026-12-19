module

public import ApproximationPerturbation
public import CellTransport

/-!
# Literal finite amplitude, phase and profile expansions

Coefficients are globally real C-infinity functions with compact slow
support; profile coefficients are periodic in their real fast variable.
Only finitely many coefficients enter each displayed polynomial family.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

structure SmoothProfileCoefficients (ι : Type) [Fintype ι] (T : ℝ) where
  ell : ℕ → EuclideanSpace ℝ ι → ℝ
  theta : ℕ → EuclideanSpace ℝ ι → ℝ
  corrector : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ
  ell_smooth : ∀ j, ContDiff ℝ ∞ (ell j)
  theta_smooth : ∀ j, ContDiff ℝ ∞ (theta j)
  corrector_smooth : ∀ j, ContDiff ℝ ∞ (corrector j)
  ell_compact : ∀ j, HasCompactSupport (ell j)
  theta_compact : ∀ j, HasCompactSupport (theta j)
  corrector_compact : ∀ j, HasCompactSlowSupport (corrector j)
  corrector_periodic : ∀ j, IsFastPeriodic T (corrector j)

def finiteAmplitudeFamily (f : ℕ → EuclideanSpace ℝ ι → ℝ) (M : ℕ)
    (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, z.2 ^ j * f j z.1

def finiteProfileFamily (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (M : ℕ)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  leadingProfile p hp z.1 + ∑ j ∈ Finset.range M, z.2 ^ (j + 1) * v j z.1

theorem finiteAmplitudeFamily_contDiff (f : ℕ → EuclideanSpace ℝ ι → ℝ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (M : ℕ) :
    ContDiff ℝ ∞ (finiteAmplitudeFamily f M) := by
  induction M with
  | zero =>
    have heq : finiteAmplitudeFamily f 0 = fun _ => 0 := by
      funext z
      simp [finiteAmplitudeFamily]
    rw [heq]
    exact contDiff_const
  | succ M ih =>
    have heq : finiteAmplitudeFamily f (M + 1) = fun z => finiteAmplitudeFamily f M z + z.2 ^ M * f M z.1 := by
      funext z
      simp only [finiteAmplitudeFamily, Finset.sum_range_succ]
    rw [heq]
    exact ih.add ((contDiff_snd.pow M).mul ((hf M).comp contDiff_fst))

theorem finiteProfileFamily_contDiff (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ) :
    ContDiff ℝ ∞ (finiteProfileFamily p hp v M) := by
  induction M with
  | zero =>
    have heq : finiteProfileFamily p hp v 0 = fun z => leadingProfile p hp z.1 := by
      funext z
      simp [finiteProfileFamily]
    rw [heq]
    exact (leadingProfile_contDiff (ι := ι) p hp).comp contDiff_fst
  | succ M ih =>
    have heq : finiteProfileFamily p hp v (M + 1) = fun z => finiteProfileFamily p hp v M z + z.2 ^ (M + 1) * v M z.1 := by
      funext z
      simp only [finiteProfileFamily, Finset.sum_range_succ]
      ring
    rw [heq]
    exact ih.add ((contDiff_snd.pow (M + 1)).mul ((hv M).comp contDiff_fst))

theorem finiteProfileFamily_at_zero (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (M : ℕ) :
    profileFamilyAt (finiteProfileFamily p hp v M) 0 = leadingProfile p hp := by
  funext z
  simp [profileFamilyAt, finiteProfileFamily]

theorem finiteProfileFamily_periodic (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (hv : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ) :
    IsFastPeriodicFamily (profilePeriod p) (finiteProfileFamily p hp v M) := by
  intro h x s
  change wave p hp (s + profilePeriod p) + (∑ j ∈ Finset.range M, h ^ (j + 1) * v j (x, s + profilePeriod p)) = _
  have hw : wave p hp (s + profilePeriod p) = wave p hp s := by convert! wave_periodic p hp s using 1
  rw [hw]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hvj : v j (x, s + profilePeriod p) = v j (x, s) := by convert! hv j x s using 1
  rw [hvj]

theorem finiteAmplitudeFamily_update (f : ℕ → EuclideanSpace ℝ ι → ℝ)
    (M : ℕ) (e : EuclideanSpace ℝ ι → ℝ) :
    finiteAmplitudeFamily (Function.update f M e) (M + 1) =
      amplitudePerturbation M (finiteAmplitudeFamily f M) e := by
  funext z
  have hsum : (∑ j ∈ Finset.range M, z.2 ^ j * Function.update f M e j z.1) =
      ∑ j ∈ Finset.range M, z.2 ^ j * f j z.1 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hj))]
  simp only [finiteAmplitudeFamily, Finset.sum_range_succ, amplitudePerturbation]
  rw [hsum, Function.update_self]

theorem finiteProfileFamily_update (p : ℝ) (hp : 1 < p)
    (f : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (M : ℕ) (v : EuclideanSpace ℝ ι × ℝ → ℝ) :
    finiteProfileFamily p hp (Function.update f M v) (M + 1) =
      profilePerturbation M (finiteProfileFamily p hp f M) v := by
  funext z
  have hsum : (∑ j ∈ Finset.range M, z.2 ^ (j + 1) * Function.update f M v j z.1) =
      ∑ j ∈ Finset.range M, z.2 ^ (j + 1) * f j z.1 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hj))]
  simp only [finiteProfileFamily, Finset.sum_range_succ, profilePerturbation]
  rw [hsum, Function.update_self]
  ring

def zeroProfileCoefficients (T : ℝ) : SmoothProfileCoefficients ι T where
  ell := fun _ _ => 0
  theta := fun _ _ => 0
  corrector := fun _ _ => 0
  ell_smooth := fun _ => contDiff_const
  theta_smooth := fun _ => contDiff_const
  corrector_smooth := fun _ => contDiff_const
  ell_compact := by intro j; simp [HasCompactSupport]
  theta_compact := by intro j; simp [HasCompactSupport]
  corrector_compact := by
    intro j
    exact ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩
  corrector_periodic := fun _ _ _ => rfl

def updateProfileCoefficients {T : ℝ} (d : SmoothProfileCoefficients ι T)
    (M : ℕ) (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (hec : HasCompactSupport e) (htc : HasCompactSupport t)
    (hvc : HasCompactSlowSupport v) (hvp : IsFastPeriodic T v) : SmoothProfileCoefficients ι T where
  ell := Function.update d.ell M e
  theta := Function.update d.theta M t
  corrector := Function.update d.corrector M v
  ell_smooth := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using he
    · simpa only [Function.update_of_ne hj] using d.ell_smooth j
  theta_smooth := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne hj] using d.theta_smooth j
  corrector_smooth := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne hj] using d.corrector_smooth j
  ell_compact := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using hec
    · simpa only [Function.update_of_ne hj] using d.ell_compact j
  theta_compact := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using htc
    · simpa only [Function.update_of_ne hj] using d.theta_compact j
  corrector_compact := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using hvc
    · simpa only [Function.update_of_ne hj] using d.corrector_compact j
  corrector_periodic := by
    intro j
    by_cases hj : j = M
    · subst j; simpa only [Function.update_self] using hvp
    · simpa only [Function.update_of_ne hj] using d.corrector_periodic j

end

end WeightedCalderon.Profile
