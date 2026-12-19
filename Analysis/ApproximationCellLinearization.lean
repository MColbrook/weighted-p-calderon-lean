module

public import ApproximationPerturbation

/-!
# Actual amplitude and phase contributions to the cell linearization

These are source equation (4.6)'s transport coefficients. The amplitude
identities reuse the proved Bq=(p-1)J(q), and the phase identities reuse
the actual derivative of J(q). No tensor or transport formula is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

theorem transportAction_amplitude_linearization_first (p : ℝ) (hp : 1 < p) (s : ℝ) :
    (p - 1) * cellB11 p hp s * wave p hp s +
      deriv (fun r => cellB12 p hp r * wave p hp r) s + (p - 1) * profileFluxFirst p hp s =
      transportAction p (cellB11 p hp) (cellB12 p hp) (wave p hp) s := by
  have hd : deriv (fun r => cellB12 p hp r * wave p hp r) s =
      deriv (cellB12 p hp) s * wave p hp s + cellB12 p hp s * waveSlope p hp s := by
    convert! (((cellB12_contDiff p hp).differentiable (by simp) s).hasDerivAt.mul
      (wave_hasDerivAt p hp s)).deriv using 1
  unfold transportAction
  rw [hd, ← cellB_times_profile_first, deriv_wave]
  ring

theorem transportAction_amplitude_linearization_second (p : ℝ) (hp : 1 < p) (s : ℝ) :
    (p - 1) * cellB12 p hp s * wave p hp s +
      deriv (fun r => cellB22 p hp r * wave p hp r) s + (p - 1) * profileFluxSecond p hp s =
      transportAction p (cellB12 p hp) (cellB22 p hp) (wave p hp) s := by
  have hd : deriv (fun r => cellB22 p hp r * wave p hp r) s =
      deriv (cellB22 p hp) s * wave p hp s + cellB22 p hp s * waveSlope p hp s := by
    convert! (((cellB22_contDiff p hp).differentiable (by simp) s).hasDerivAt.mul
      (wave_hasDerivAt p hp s)).deriv using 1
  unfold transportAction
  rw [hd, ← cellB_times_profile_second, deriv_wave]
  ring

theorem transportAction_phase_linearization_first (p : ℝ) (hp : 1 < p) (s : ℝ) :
    (p - 1) * cellB11 p hp s * waveSlope p hp s +
      deriv (fun r => cellB12 p hp r * waveSlope p hp r) s + deriv (profileFluxFirst p hp) s =
      transportAction p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp) s := by
  have hd : deriv (fun r => cellB12 p hp r * waveSlope p hp r) s =
      deriv (cellB12 p hp) s * waveSlope p hp s + cellB12 p hp s * deriv (waveSlope p hp) s := by
    convert! (((cellB12_contDiff p hp).differentiable (by simp) s).hasDerivAt.mul
      ((waveSlope_hasDerivAt p hp s).differentiableAt.hasDerivAt)).deriv using 1
  unfold transportAction
  rw [hd, (profileFluxFirst_hasDerivAt_cell p hp s).deriv]
  ring

theorem transportAction_phase_linearization_second (p : ℝ) (hp : 1 < p) (s : ℝ) :
    (p - 1) * cellB12 p hp s * waveSlope p hp s +
      deriv (fun r => cellB22 p hp r * waveSlope p hp r) s + deriv (profileFluxSecond p hp) s =
      transportAction p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp) s := by
  have hd : deriv (fun r => cellB22 p hp r * waveSlope p hp r) s =
      deriv (cellB22 p hp) s * waveSlope p hp s + cellB22 p hp s * deriv (waveSlope p hp) s := by
    convert! (((cellB22_contDiff p hp).differentiable (by simp) s).hasDerivAt.mul
      ((waveSlope_hasDerivAt p hp s).differentiableAt.hasDerivAt)).deriv using 1
  unfold transportAction
  rw [hd, (profileFluxSecond_hasDerivAt_cell p hp s).deriv]
  ring

/-- The two actual tensor rows and their actual fast derivative give
exactly L v plus all four source transport terms. The two scalar row
equalities are instantiated below by the true full-dimensional derivative. -/
theorem cell_linearization_from_rows (p : ℝ) (hp : 1 < p)
    (v Fa Fb : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (eA eB tA tB : ℝ)
    (hFa : ∀ s, Fa s = cellB11 p hp s * (v s + wave p hp s * eA + waveSlope p hp s * tA) +
      cellB12 p hp s * (deriv v s + wave p hp s * eB + waveSlope p hp s * tB))
    (hFb : ∀ s, Fb s = cellB12 p hp s * (v s + wave p hp s * eA + waveSlope p hp s * tA) +
      cellB22 p hp s * (deriv v s + wave p hp s * eB + waveSlope p hp s * tB)) (s : ℝ) :
    (p - 1) * Fa s + deriv Fb s +
      (p - 1) * (eA * profileFluxFirst p hp s + eB * profileFluxSecond p hp s) +
      tA * deriv (profileFluxFirst p hp) s + tB * deriv (profileFluxSecond p hp) s =
      cellOperator p hp v s + transportResidual p hp (fun _ => 0) eA eB tA tB s := by
  let base : ℝ → ℝ := fun r => cellB12 p hp r * v r + cellB22 p hp r * deriv v r
  let A1 : ℝ → ℝ := fun r => cellB12 p hp r * wave p hp r
  let A2 : ℝ → ℝ := fun r => cellB22 p hp r * wave p hp r
  let P1 : ℝ → ℝ := fun r => cellB12 p hp r * waveSlope p hp r
  let P2 : ℝ → ℝ := fun r => cellB22 p hp r * waveSlope p hp r
  have hvd := (contDiff_infty_iff_deriv.mp hv).2
  have hb : ContDiff ℝ ∞ base := ((cellB12_contDiff p hp).mul hv).add ((cellB22_contDiff p hp).mul hvd)
  have hA1 : ContDiff ℝ ∞ A1 := (cellB12_contDiff p hp).mul (wave_contDiff p hp)
  have hA2 : ContDiff ℝ ∞ A2 := (cellB22_contDiff p hp).mul (wave_contDiff p hp)
  have hP1 : ContDiff ℝ ∞ P1 := (cellB12_contDiff p hp).mul (waveSlope_contDiff p hp)
  have hP2 : ContDiff ℝ ∞ P2 := (cellB22_contDiff p hp).mul (waveSlope_contDiff p hp)
  have hfun : Fb = fun r => base r + eA * A1 r + eB * A2 r + tA * P1 r + tB * P2 r := by
    funext r
    rw [hFb]
    dsimp only [base, A1, A2, P1, P2]
    ring
  have hd : deriv (fun r => base r + eA * A1 r + eB * A2 r + tA * P1 r + tB * P2 r) s =
      deriv base s + eA * deriv A1 s + eB * deriv A2 s + tA * deriv P1 s + tB * deriv P2 s := by
    convert! (((((hb.differentiable (by simp) s).hasDerivAt.add
      ((hA1.differentiable (by simp) s).hasDerivAt.const_mul eA)).add
      ((hA2.differentiable (by simp) s).hasDerivAt.const_mul eB)).add
      ((hP1.differentiable (by simp) s).hasDerivAt.const_mul tA)).add
      ((hP2.differentiable (by simp) s).hasDerivAt.const_mul tB)).deriv using 1
  rw [hFa, hfun, hd]
  unfold cellOperator transportResidual
  rw [← transportAction_amplitude_linearization_first p hp s,
    ← transportAction_amplitude_linearization_second p hp s,
    ← transportAction_phase_linearization_first p hp s,
    ← transportAction_phase_linearization_second p hp s]
  dsimp only [base, A1, A2, P1, P2]
  ring

variable {ι : Type} [Fintype ι]

theorem gradient_apply_eq_coordinateDerivative (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) : gradient f x i = coordinateDerivative i f x := by
  rw [← EuclideanSpace.inner_basisFun_real ι (gradient f x) i, inner_gradient_left]
  rfl

theorem fluxPerturbationField_zero_first (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι) (hab : a ≠ b)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp)
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    fluxPerturbationField J n a b ell theta W e t v ((x, s), 0) a =
      cellB11 p hp s * (v (x, s) + wave p hp s * coordinateDerivative a e x + waveSlope p hp s * coordinateDerivative a t x) +
      cellB12 p hp s * (fastProfileDerivative v (x, s) + wave p hp s * coordinateDerivative b e x + waveSlope p hp s * coordinateDerivative b t x) := by
  classical
  rw [fluxPerturbationField_zero J p hp n a b ell theta W e t v hW0 hDJq x s,
    fluxDerivative_euclideanWave_first p hp a b hab s]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    hab, hab.symm, gradient_apply_eq_coordinateDerivative]

theorem fluxPerturbationField_zero_second (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι) (hab : a ≠ b)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp)
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    fluxPerturbationField J n a b ell theta W e t v ((x, s), 0) b =
      cellB12 p hp s * (v (x, s) + wave p hp s * coordinateDerivative a e x + waveSlope p hp s * coordinateDerivative a t x) +
      cellB22 p hp s * (fastProfileDerivative v (x, s) + wave p hp s * coordinateDerivative b e x + waveSlope p hp s * coordinateDerivative b t x) := by
  classical
  rw [fluxPerturbationField_zero J p hp n a b ell theta W e t v hW0 hDJq x s,
    fluxDerivative_euclideanWave_second p hp a b hab s]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    hab, hab.symm, gradient_apply_eq_coordinateDerivative]

/-- Concrete cell linearization of the leading value of the actual
nonlinear flux perturbation field. The derivative tensor and the two
transport pairs are the literal objects from the preceding constructions. -/
theorem fluxPerturbationField_leading_cell (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι) (hab : a ≠ b)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp)
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    (p - 1) * fluxPerturbationField J n a b ell theta W e t v ((x, s), 0) a +
      deriv (fun r => fluxPerturbationField J n a b ell theta W e t v ((x, r), 0) b) s +
      (p - 1) * (coordinateDerivative a e x * profileFluxFirst p hp s +
        coordinateDerivative b e x * profileFluxSecond p hp s) +
      coordinateDerivative a t x * deriv (profileFluxFirst p hp) s +
      coordinateDerivative b t x * deriv (profileFluxSecond p hp) s =
      cellOperator p hp (fun r => v (x, r)) s +
        transportResidual p hp (fun _ => 0) (coordinateDerivative a e x) (coordinateDerivative b e x)
          (coordinateDerivative a t x) (coordinateDerivative b t x) s := by
  let vx : ℝ → ℝ := fun r => v (x, r)
  let Fa : ℝ → ℝ := fun r => fluxPerturbationField J n a b ell theta W e t v ((x, r), 0) a
  let Fb : ℝ → ℝ := fun r => fluxPerturbationField J n a b ell theta W e t v ((x, r), 0) b
  have hvx : ContDiff ℝ ∞ vx := hv.comp (contDiff_const.prodMk contDiff_id)
  have hFa : ∀ r, Fa r = cellB11 p hp r *
      (vx r + wave p hp r * coordinateDerivative a e x + waveSlope p hp r * coordinateDerivative a t x) +
      cellB12 p hp r * (deriv vx r + wave p hp r * coordinateDerivative b e x +
        waveSlope p hp r * coordinateDerivative b t x) := by
    intro r
    simpa only [Fa, vx, fastProfileDerivative] using
      fluxPerturbationField_zero_first J p hp n a b hab ell theta W e t v hW0 hDJq x r
  have hFb : ∀ r, Fb r = cellB12 p hp r *
      (vx r + wave p hp r * coordinateDerivative a e x + waveSlope p hp r * coordinateDerivative a t x) +
      cellB22 p hp r * (deriv vx r + wave p hp r * coordinateDerivative b e x +
        waveSlope p hp r * coordinateDerivative b t x) := by
    intro r
    simpa only [Fb, vx, fastProfileDerivative] using
      fluxPerturbationField_zero_second J p hp n a b hab ell theta W e t v hW0 hDJq x r
  exact cell_linearization_from_rows p hp vx Fa Fb hvx (coordinateDerivative a e x)
    (coordinateDerivative b e x) (coordinateDerivative a t x) (coordinateDerivative b t x) hFa hFb s

end

end WeightedCalderon.Profile
