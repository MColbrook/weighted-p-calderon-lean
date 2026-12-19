module

public import InverseParametricComposition

/-!
# Actual transformed finite approximate amplitude

The source relative amplitude is exactly a cosine plus h times the
pullback of a genuinely smooth periodic quotient. The quotient is an
actual fundamental-theorem integral of the literal finite profile.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def finiteRelativeCorrection (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (M : ℕ)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  Approximation.smoothDivide (finiteProfileFamily p hp v M) z / phaseRadius p hp z.1.2

theorem finiteRelativeCorrection_contDiff (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ) :
    ContDiff ℝ ∞ (finiteRelativeCorrection p hp v M) := by
  have hW := finiteProfileFamily_contDiff p hp v hv M
  exact (Approximation.smoothDivide_contDiff _ hW).div
    ((phaseRadius_contDiff p hp).comp contDiff_fst.snd) (fun z => (phaseRadius_pos p hp z.1.2).ne')

theorem finiteRelativeCorrection_periodic (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ) :
    IsFastPeriodicFamily (profilePeriod p) (finiteRelativeCorrection p hp v M) := by
  have hQp := smoothDivide_fastPeriodic (finiteProfileFamily p hp v M)
    (finiteProfileFamily_contDiff p hp v hv M) (profilePeriod p) (finiteProfileFamily_periodic p hp v hvp M)
  intro h x s
  change Approximation.smoothDivide (finiteProfileFamily p hp v M) ((x, s + profilePeriod p), h) /
      phaseRadius p hp (s + profilePeriod p) = _
  have heq : Approximation.smoothDivide (finiteProfileFamily p hp v M) ((x, s + profilePeriod p), h) =
      Approximation.smoothDivide (finiteProfileFamily p hp v M) ((x, s), h) := by
    convert! hQp h x s using 1
  rw [heq, phaseRadius_periodic p hp s]
  rfl

theorem finiteProfileFamily_div_radius (p : ℝ) (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ ι × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (x : EuclideanSpace ℝ ι) (s h : ℝ) :
    finiteProfileFamily p hp v M ((x, s), h) / phaseRadius p hp s =
      Real.cos (chi p hp s) + h * finiteRelativeCorrection p hp v M ((x, s), h) := by
  have hfactor := Approximation.smoothDivide_factor (finiteProfileFamily p hp v M)
    (finiteProfileFamily_contDiff p hp v hv M) (x, s) h
  have hzero : finiteProfileFamily p hp v M ((x, s), 0) = wave p hp s := by
    simp [finiteProfileFamily, leadingProfile]
  rw [hzero] at hfactor
  have hW : finiteProfileFamily p hp v M ((x, s), h) = wave p hp s +
      h * Approximation.smoothDivide (finiteProfileFamily p hp v M) ((x, s), h) := by
    simpa only [smul_eq_mul] using (sub_eq_iff_eq_add.mp hfactor).trans (add_comm _ _)
  rw [hW, wave]
  unfold finiteRelativeCorrection
  field_simp [(phaseRadius_pos p hp s).ne']
  <;> ring

def actualRelativeAmplitude (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  finiteProfileFamily p hp v M
    ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h) /
      phaseRadius p hp (flattenInverse p (y 1 / h))

theorem actualRelativeAmplitude_expansion (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    actualRelativeAmplitude n p hp ell theta C v M h hh hsmall y = Real.cos (kappa p * (y 1 / h)) +
      h * finiteRelativeCorrection p hp v M
        ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h) := by
  unfold actualRelativeAmplitude
  rw [finiteProfileFamily_div_radius p hp v hv M, chi_flattenInverse]
  simp only [neg_mul, Real.cos_neg]

theorem actualRelativeAmplitude_transformed_wave (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    Real.exp (-(y 0 / h)) * approximationWave h 0 1 (amplitudeFamilyAt ell h)
      (amplitudeFamilyAt theta h) (profileFamilyAt (finiteProfileFamily p hp v M) h)
      (correctedFlattenInverse n p hp ell theta C h hh hsmall y) =
        actualRelativeAmplitude n p hp ell theta C v M h hh hsmall y :=
  correctedFlatten_transformed_amplitude n p hp ell theta _ C h hh hsmall y

theorem exists_actualRelativeAmplitude_remainder (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (δ : ℝ) (hδ : δ < C.radius) (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ (H : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ → ℝ)
      (V : Set (EuclideanSpace ℝ (Fin (n + 2)) × ℝ)),
      ContDiff ℝ ∞ H ∧ IsFastPeriodicFamily (flattenFastPeriod p) H ∧ IsOpen V ∧
      K ×ˢ Icc (-δ) δ ⊆ V ∧ V ⊆ C.parameterStrip ∧
      ∀ h : ℝ, ∀ hh : h ≠ 0, ∀ hsmall : |h| < C.radius,
        ∀ y : EuclideanSpace ℝ (Fin (n + 2)), (y, h) ∈ V →
        actualRelativeAmplitude n p hp ell theta C v M h hh hsmall =ᶠ[nhds y]
          fun x => Real.cos (kappa p * (x 1 / h)) + h * phaseFamilyPullback 1 (fun _ => 0) H h x := by
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hEq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδ K hK
  let Q := finiteRelativeCorrection p hp v M
  have hQ : ContDiff ℝ ∞ Q := finiteRelativeCorrection_contDiff p hp v hv M
  have hQp : IsFastPeriodicFamily (profilePeriod p) Q := finiteRelativeCorrection_periodic p hp v hv hvp M
  let H := inverseComposedParametricFamily n p R Q
  have hH : ContDiff ℝ ∞ H := inverseComposedParametricFamily_contDiff n p R Q hR hQ
  have hHp : IsFastPeriodicFamily (flattenFastPeriod p) H := inverseComposedParametricFamily_periodic n p hp R Q hRp hQp
  refine ⟨H, V, hH, hHp, hV, hKV, hVU, fun h hh hsmall y hy => ?_⟩
  have hlocal := inverseComposedParametricFamily_eventuallyEq n p hp ell theta C h hh hsmall R V hV hEq Q y hy
  filter_upwards [hlocal] with x hx
  rw [actualRelativeAmplitude_expansion n p hp ell theta C v hv M h hh hsmall x]
  exact congrArg (fun r : ℝ => Real.cos (kappa p * (x 1 / h)) + h * r) hx

end

end WeightedCalderon.Profile
