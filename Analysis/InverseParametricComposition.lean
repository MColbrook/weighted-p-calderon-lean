module

public import InverseCompositionFamily

/-!
# Actual pullback of a smooth periodic coefficient family

This version keeps the small parameter inside the original coefficient,
so it applies to the actual finite corrector polynomials as well as fixed
coefficients. The coordinate inverse and phase are actual proved maps.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

def inverseComposedParametricFamily (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) : ℝ :=
  A ((euclideanAverageInverseCLM n p z.1.1 + z.2 • R z, flattenInverse p z.1.2), z.2)

theorem inverseComposedParametricFamily_contDiff (n : ℕ) (p : ℝ)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (inverseComposedParametricFamily n p R A) := by
  have hslow : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      euclideanAverageInverseCLM n p z.1.1 + z.2 • R z) :=
    ((euclideanAverageInverseCLM n p).contDiff.comp contDiff_fst.fst).add
      (contDiff_snd.smul hR)
  convert! hA.comp ((hslow.prodMk ((flattenInverse_contDiff p).comp contDiff_fst.snd)).prodMk contDiff_snd) using 1

theorem inverseComposedParametricFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (hRp : IsFastPeriodicFamily (flattenFastPeriod p) R)
    (hAp : IsFastPeriodicFamily (profilePeriod p) A) :
    IsFastPeriodicFamily (flattenFastPeriod p) (inverseComposedParametricFamily n p R A) := by
  intro h y s
  change A ((euclideanAverageInverseCLM n p y + h • R ((y, s + flattenFastPeriod p), h),
      flattenInverse p (s + flattenFastPeriod p)), h) = _
  have hRvalue : R ((y, s + flattenFastPeriod p), h) = R ((y, s), h) := by
    convert! hRp h y s using 1
  rw [hRvalue, flattenInverse_period_shift p hp]
  exact hAp _ _ _

theorem inverseComposedParametricFamily_eventuallyEq (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (R : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → EuclideanSpace ℝ (Fin (n + 2)))
    (V : Set (EuclideanSpace ℝ (Fin (n + 2)) × ℝ)) (hV : IsOpen V)
    (hEq : ∀ z ∈ V, ∀ s : ℝ,
      R ((z.1, s), z.2) = correctedInverseRemainderFamily n p hp ell theta C (z, s))
    (A : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 2))) (hy : (y, h) ∈ V) :
    (fun x => A ((correctedFlattenInverse n p hp ell theta C h hh hsmall x,
        flattenInverse p (x 1 / h)), h)) =ᶠ[nhds y]
      phaseFamilyPullback 1 (fun _ => 0) (inverseComposedParametricFamily n p R A) h := by
  have hW : IsOpen {x : EuclideanSpace ℝ (Fin (n + 2)) | (x, h) ∈ V} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  filter_upwards [hW.mem_nhds hy] with x hx
  have heq := correctedFlattenInverse_decomposition n p hp ell theta C h hh hsmall x
  rw [← hEq (x, h) hx (x 1 / h)] at heq
  simp only [phaseFamilyPullback, approximationPhase, amplitudeFamilyAt, waveCoordinate_apply,
    Pi.zero_apply, add_zero, inverseComposedParametricFamily]
  rw [heq]

end

end WeightedCalderon.Profile
