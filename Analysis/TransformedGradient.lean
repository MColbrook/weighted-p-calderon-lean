module

public import RelativeAmplitudeGradient
public import TransformedFlux

/-!
# Actual gradient chain rule for an exponential relative amplitude

These are identities for Mathlib's gradient and the actual Frechet
Jacobian and Hilbert-space adjoint. The corrected finite amplitude is
proved smooth, so the identities apply to the constructed source map.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def relativeWave (h : ℝ) (i : ι) (a : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ := Real.exp (waveCoordinate i y / h) * a y

theorem relativeWave_contDiff (h : ℝ) (i : ι) (a : EuclideanSpace ℝ ι → ℝ)
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (relativeWave h i a) :=
  (((waveCoordinate i).contDiff.div_const h).exp).mul ha

theorem gradient_relativeWave (h : ℝ) (hh : h ≠ 0) (i : ι) (a : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) (ha : DifferentiableAt ℝ a y) :
    gradient (relativeWave h i a) y = (Real.exp (waveCoordinate i y / h) / h) • relativeGradient i h a y := by
  have hd := ((waveCoordinate_div_hasFDerivAt i h y).exp).mul ha.hasFDerivAt
  change HasFDerivAt (relativeWave h i a) _ y at hd
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  apply ContinuousLinearMap.ext
  intro v
  change ⟪gradient (relativeWave h i a) y, v⟫_ℝ =
    ⟪(Real.exp (waveCoordinate i y / h) / h) • relativeGradient i h a y, v⟫_ℝ
  rw [inner_gradient_left, hd.fderiv]
  simp [relativeGradient, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
    inner_gradient_left, ContinuousLinearMap.comp_apply, waveCoordinate_apply, smul_eq_mul]
  <;> field_simp [hh] <;> ring

theorem gradient_comp_fderiv_adjoint (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hF : DifferentiableAt ℝ F x) (hf : DifferentiableAt ℝ f (F x)) :
    gradient (fun y => f (F y)) x = (fderiv ℝ F x).adjoint (gradient f (F x)) := by
  have hd := hf.hasFDerivAt.comp x hF.hasFDerivAt
  change HasFDerivAt (fun y => f (F y)) _ x at hd
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  apply ContinuousLinearMap.ext
  intro v
  change ⟪gradient (fun y => f (F y)) x, v⟫_ℝ =
    ⟪(fderiv ℝ F x).adjoint (gradient f (F x)), v⟫_ℝ
  rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.adjoint_inner_left,
    inner_gradient_left]
  rfl

theorem gradient_composedRelativeWave (h : ℝ) (hh : h ≠ 0) (i : ι)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hF : DifferentiableAt ℝ F x) (ha : DifferentiableAt ℝ a (F x)) :
    gradient (fun y => relativeWave h i a (F y)) x =
      (Real.exp (waveCoordinate i (F x) / h) / h) •
        (fderiv ℝ F x).adjoint (relativeGradient i h a (F x)) := by
  have hrel : DifferentiableAt ℝ (relativeWave h i a) (F x) := by
    change DifferentiableAt ℝ (fun y => Real.exp (waveCoordinate i y / h) * a y) (F x)
    convert! (((waveCoordinate_div_hasFDerivAt i h (F x)).differentiableAt.exp).mul ha) using 1
  rw [gradient_comp_fderiv_adjoint F (relativeWave h i a) x hF hrel,
    gradient_relativeWave h hh i a (F x) ha, map_smul]

theorem actualRelativeAmplitude_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    ContDiff ℝ ∞ (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall) := by
  have hX := correctedFlattenInverse_contDiff n p hp ell theta C h hh hsmall
  have hfast : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 2)) => flattenInverse p (y 1 / h)) := by
    convert! (flattenInverse_contDiff p).comp ((waveCoordinate (1 : Fin (n + 2))).contDiff.div_const h) using 1
    funext y
    simp
  have hc : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin (n + 2)) => h) := contDiff_const
  have hparam : ContDiff ℝ ∞ (fun y =>
      ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h)) :=
    (hX.prodMk hfast).prodMk hc
  have hW := (finiteProfileFamily_contDiff p hp v hv M).comp hparam
  have hR := (phaseRadius_contDiff p hp).comp hfast
  convert! hW.div hR (fun y => (phaseRadius_pos p hp _).ne') using 1

theorem approximationWave_eq_composedRelativeWave (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    approximationWave h 0 1 (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
      (profileFamilyAt (finiteProfileFamily p hp v M) h) =
      fun x => relativeWave h 0 (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall)
        (correctedFlatten n p hp h ell theta x) := by
  funext x
  let y := correctedFlatten n p hp h ell theta x
  have ht := actualRelativeAmplitude_transformed_wave n p hp ell theta C v M h hh hsmall y
  have hxy : correctedFlattenInverse n p hp ell theta C h hh hsmall y = x :=
    correctedFlatten_left_inverse n p hp ell theta C h hh hsmall x
  rw [hxy] at ht
  unfold relativeWave
  rw [waveCoordinate_apply]
  calc
    _ = Real.exp (y 0 / h) * (Real.exp (-(y 0 / h)) * approximationWave h 0 1
        (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
        (profileFamilyAt (finiteProfileFamily p hp v M) h) x) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ = _ := congrArg (fun r : ℝ => Real.exp (y 0 / h) * r) ht

theorem gradient_approximationWave_corrected (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j)) (M : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    gradient (approximationWave h 0 1 (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h)
      (profileFamilyAt (finiteProfileFamily p hp v M) h)) x =
      (Real.exp (correctedFlatten n p hp h ell theta x 0 / h) / h) •
        (fderiv ℝ (correctedFlatten n p hp h ell theta) x).adjoint
          (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh hsmall)
            (correctedFlatten n p hp h ell theta x)) := by
  rw [approximationWave_eq_composedRelativeWave n p hp ell theta C v M h hh hsmall]
  simpa only [waveCoordinate_apply] using gradient_composedRelativeWave h hh 0
    (correctedFlatten n p hp h ell theta) _ x
    ((correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth).differentiable (by simp) x)
    ((actualRelativeAmplitude_contDiff n p hp ell theta C v hv M h hh hsmall).differentiable (by simp) _)

end

end WeightedCalderon.Profile
