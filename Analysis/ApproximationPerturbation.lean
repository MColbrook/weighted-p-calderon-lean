module

public import ApproximationFamily
public import ApproximationLeading
public import ApproximationPeriodicity

/-!
# Actual h-power corrections of the normalized gradient

The new amplitude/phase pair enters at h^n and the new profile at h^(n+1).
The normalized-gradient perturbation is derived from actual gradient and
derivative sum rules, with a jointly smooth explicit factor.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem gradient_add_const_mul (f g : EuclideanSpace ℝ ι → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ ι) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + c * g y) x = gradient f x + c • gradient g x := by
  have hD : fderiv ℝ (fun y => f y + c * g y) x = fderiv ℝ f x + c • fderiv ℝ g x := by
    convert! (hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).fderiv using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  simpa only [map_add, map_smul, toDual_gradient] using hD

theorem deriv_add_const_mul (f g : ℝ → ℝ) (c s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    deriv (fun t => f t + c * g t) s = deriv f s + c * deriv g s := by
  have hd : HasDerivAt (fun t => f t + c * g t) (deriv f s + c * deriv g s) s := by
    convert! hf.hasDerivAt.add (hg.hasDerivAt.const_mul c) using 1
  exact hd.deriv

def amplitudePerturbation (n : ℕ) (ell : EuclideanSpace ℝ ι × ℝ → ℝ)
    (e : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  ell z + z.2 ^ n * e z.1

def profilePerturbation (n : ℕ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (v : EuclideanSpace ℝ ι × ℝ → ℝ) (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  W z + z.2 ^ (n + 1) * v z.1

theorem amplitudePerturbation_contDiff (n : ℕ) (ell : EuclideanSpace ℝ ι × ℝ → ℝ)
    (e : EuclideanSpace ℝ ι → ℝ) (hell : ContDiff ℝ ∞ ell) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (amplitudePerturbation n ell e) := by
  convert! hell.add ((contDiff_snd.pow n).mul (he.comp contDiff_fst)) using 1

theorem profilePerturbation_contDiff (n : ℕ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (v : EuclideanSpace ℝ ι × ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (profilePerturbation n W v) := by
  convert! hW.add ((contDiff_snd.pow (n + 1)).mul (hv.comp contDiff_fst)) using 1

theorem amplitudeFamilyAt_hasFDerivAt (ell : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (x : EuclideanSpace ℝ ι) (h : ℝ) :
    HasFDerivAt (amplitudeFamilyAt ell h) (Parametric.partialFirst ell (x, h)) x := by
  convert! Parametric.partialFirst_hasFDerivAt ell hell x h using 1

theorem profileFamilyAt_hasFDerivAt (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) (z : EuclideanSpace ℝ ι × ℝ) (h : ℝ) :
    HasFDerivAt (profileFamilyAt W h) (Parametric.partialFirst W (z, h)) z := by
  convert! Parametric.partialFirst_hasFDerivAt W hW z h using 1

theorem gradient_amplitudePerturbationAt (n : ℕ) (ell : EuclideanSpace ℝ ι × ℝ → ℝ)
    (e : EuclideanSpace ℝ ι → ℝ) (hell : ContDiff ℝ ∞ ell) (he : ContDiff ℝ ∞ e)
    (x : EuclideanSpace ℝ ι) (h : ℝ) :
    gradient (amplitudeFamilyAt (amplitudePerturbation n ell e) h) x =
      gradient (amplitudeFamilyAt ell h) x + h ^ n • gradient e x := by
  change gradient (fun y => amplitudeFamilyAt ell h y + h ^ n * e y) x = _
  exact gradient_add_const_mul _ _ _ _ (amplitudeFamilyAt_hasFDerivAt ell hell x h).differentiableAt
    (he.differentiable (by simp) x)

theorem fastProfileDerivative_profilePerturbation (n : ℕ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) (z : EuclideanSpace ℝ ι × ℝ) (h : ℝ) :
    fastProfileDerivative (profileFamilyAt (profilePerturbation n W v) h) z =
      fastProfileDerivative (profileFamilyAt W h) z + h ^ (n + 1) * fastProfileDerivative v z := by
  have hOld := hasDerivAt_fastSlice (profileFamilyAt W h) z.1 z.2
    (profileFamilyAt_hasFDerivAt W hW z h).differentiableAt
  have hNew := hasDerivAt_fastSlice v z.1 z.2 (hv.differentiable (by simp) z)
  change deriv (fun s => profileFamilyAt W h (z.1, s) + h ^ (n + 1) * v (z.1, s)) z.2 = _
  exact deriv_add_const_mul _ _ _ _ hOld.differentiableAt hNew.differentiableAt

theorem slowProfileGradient_profilePerturbation (n : ℕ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) (z : EuclideanSpace ℝ ι × ℝ) (h : ℝ) :
    slowProfileGradient (profileFamilyAt (profilePerturbation n W v) h) z =
      slowProfileGradient (profileFamilyAt W h) z + h ^ (n + 1) • slowProfileGradient v z := by
  have hOld := hasFDerivAt_slowSlice (profileFamilyAt W h) z.1 z.2
    (profileFamilyAt_hasFDerivAt W hW z h).differentiableAt
  have hNew := hasFDerivAt_slowSlice v z.1 z.2 (hv.differentiable (by simp) z)
  change gradient (fun x => profileFamilyAt W h (x, z.2) + h ^ (n + 1) * v (x, z.2)) z.1 = _
  exact gradient_add_const_mul _ _ _ _ hOld.differentiableAt hNew.differentiableAt

def gradientPerturbationField (n : ℕ) (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (e t : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι × ℝ → ℝ) (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : EuclideanSpace ℝ ι :=
  v z.1 • EuclideanSpace.basisFun ι ℝ a + fastProfileDerivative v z.1 • EuclideanSpace.basisFun ι ℝ b +
  profileFamilyAt W z.2 z.1 • gradient e z.1.1 +
  fastProfileDerivative (profileFamilyAt W z.2) z.1 • gradient t z.1.1 +
  z.2 • (slowProfileGradient v z.1 + v z.1 • gradient (amplitudeFamilyAt ell z.2) z.1.1 +
    fastProfileDerivative v z.1 • gradient (amplitudeFamilyAt theta z.2) z.1.1) +
  z.2 ^ (n + 1) • (v z.1 • gradient e z.1.1 + fastProfileDerivative v z.1 • gradient t z.1.1)

theorem gradientPerturbationField_contDiff (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (gradientPerturbationField n a b ell theta W e t v) := by
  have hvl : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => v z.1) := hv.comp contDiff_fst
  have hvs : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => fastProfileDerivative v z.1) := by
    convert! (fastVectorDerivative_contDiff v hv).comp contDiff_fst using 1
  have hvg : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => slowProfileGradient v z.1) :=
    (slowProfileGradient_contDiff v hv).comp contDiff_fst
  have heg : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => gradient e z.1.1) :=
    (gradient_contDiff e he).comp contDiff_fst.fst
  have htg : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => gradient t z.1.1) :=
    (gradient_contDiff t ht).comp contDiff_fst.fst
  have hEl := amplitudeGradient_family_contDiff ell hell
  have hTheta := amplitudeGradient_family_contDiff theta htheta
  have hWs := fastProfileDerivative_family_contDiff W hW
  have hWv : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => profileFamilyAt W z.2 z.1) := by
    convert! hW using 1
  have h₁ : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => v z.1 • EuclideanSpace.basisFun ι ℝ a) :=
    hvl.smul contDiff_const
  have h₂ : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      fastProfileDerivative v z.1 • EuclideanSpace.basisFun ι ℝ b) := hvs.smul contDiff_const
  have hr : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => z.2 •
      (slowProfileGradient v z.1 + v z.1 • gradient (amplitudeFamilyAt ell z.2) z.1.1 +
        fastProfileDerivative v z.1 • gradient (amplitudeFamilyAt theta z.2) z.1.1)) :=
    contDiff_snd.smul ((hvg.add (hvl.smul hEl)).add (hvs.smul hTheta))
  have hc : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      z.2 ^ (n + 1) • (v z.1 • gradient e z.1.1 + fastProfileDerivative v z.1 • gradient t z.1.1)) :=
    (contDiff_snd.pow (n + 1)).smul ((hvl.smul heg).add (hvs.smul htg))
  convert! (((((h₁.add h₂).add (hWv.smul heg)).add (hWs.smul htg)).add hr).add hc) using 1

/-- Exact h^(n+1) normalized-gradient perturbation, derived before any
linearization of the nonlinear flux or of the PDE. -/
theorem normalizedGradientFamily_perturbation (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) :
    normalizedGradientFamily a b (amplitudePerturbation n ell e) (amplitudePerturbation n theta t)
      (profilePerturbation n W v) z = normalizedGradientFamily a b ell theta W z +
      z.2 ^ (n + 1) • gradientPerturbationField n a b ell theta W e t v z := by
  unfold normalizedGradientFamily normalizedApproximationGradient
  rw [fastProfileDerivative_profilePerturbation n W v hW hv,
    slowProfileGradient_profilePerturbation n W v hW hv,
    gradient_amplitudePerturbationAt n ell e hell he,
    gradient_amplitudePerturbationAt n theta t htheta ht]
  dsimp only [profileFamilyAt, profilePerturbation, gradientPerturbationField]
  simp only [pow_succ]
  module

theorem profilePerturbation_at_zero (n : ℕ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (v : EuclideanSpace ℝ ι × ℝ → ℝ) :
    profileFamilyAt (profilePerturbation n W v) 0 = profileFamilyAt W 0 := by
  funext z
  simp [profileFamilyAt, profilePerturbation]

theorem profilePerturbation_periodic (n : ℕ) (T : ℝ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : IsFastPeriodicFamily T W) (hv : IsFastPeriodic T v) :
    IsFastPeriodicFamily T (profilePerturbation n W v) := by
  intro h x s
  have hWv : W ((x, s + T), h) = W ((x, s), h) := by convert! hW h x s using 1
  have hvv : v (x, s + T) = v (x, s) := by convert! hv x s using 1
  dsimp only [profilePerturbation]
  rw [hWv, hvv]

theorem normalizedGradientFamily_zero_of_leading (p : ℝ) (hp : 1 < p) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    normalizedGradientFamily a b ell theta W ((x, s), 0) = euclideanWaveVector p hp a b s := by
  change normalizedApproximationGradient 0 a b (amplitudeFamilyAt ell 0) (amplitudeFamilyAt theta 0)
    (profileFamilyAt W 0) (x, s) = _
  rw [hW0]
  exact normalizedGradient_zero_leading p hp a b _ _ x s

theorem gradientPerturbationField_zero (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    gradientPerturbationField n a b ell theta W e t v ((x, s), 0) =
      v (x, s) • EuclideanSpace.basisFun ι ℝ a +
        fastProfileDerivative v (x, s) • EuclideanSpace.basisFun ι ℝ b +
        wave p hp s • gradient e x + waveSlope p hp s • gradient t x := by
  dsimp only [gradientPerturbationField]
  rw [hW0]
  simp [leadingProfile, fastProfileDerivative, deriv_wave]

def fluxPerturbationField (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ) :
    (EuclideanSpace ℝ ι × ℝ) × ℝ → EuclideanSpace ℝ ι :=
  Approximation.nonlinearRemainder J (normalizedGradientFamily a b ell theta W)
    (gradientPerturbationField n a b ell theta W e t v) (n + 1)

theorem fluxPerturbationField_contDiff (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fluxPerturbationField J n a b ell theta W e t v) :=
  Approximation.nonlinearRemainder_contDiff J hJ _ _
    (normalizedGradientFamily_contDiff a b ell theta W hell htheta hW)
    (gradientPerturbationField_contDiff n a b ell theta W e t v hell htheta hW he ht hv) (n + 1)

/-- Genuine nonlinear flux perturbation: the explicit C-infinity factor
is obtained by integrating the true derivative of the smooth flux. -/
theorem normalizedFluxFamily_perturbation (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) :
    J (normalizedGradientFamily a b (amplitudePerturbation n ell e) (amplitudePerturbation n theta t)
      (profilePerturbation n W v) z) - J (normalizedGradientFamily a b ell theta W z) =
      z.2 ^ (n + 1) • fluxPerturbationField J n a b ell theta W e t v z := by
  rw [normalizedGradientFamily_perturbation n a b ell theta W e t v hell htheta hW he ht hv]
  exact Approximation.nonlinear_perturbation_factor J hJ _ _
    (normalizedGradientFamily_contDiff a b ell theta W hell htheta hW)
    (gradientPerturbationField_contDiff n a b ell theta W e t v hell htheta hW he ht hv) (n + 1) z

theorem fluxPerturbationField_zero (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp)
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    fluxPerturbationField J n a b ell theta W e t v ((x, s), 0) =
      fluxDerivative p 1 (euclideanWaveVector p hp a b s)
        (v (x, s) • EuclideanSpace.basisFun ι ℝ a +
          fastProfileDerivative v (x, s) • EuclideanSpace.basisFun ι ℝ b +
          wave p hp s • gradient e x + waveSlope p hp s • gradient t x) := by
  unfold fluxPerturbationField
  rw [Approximation.nonlinearRemainder_zero _ _ _ (n + 1) (by omega) (x, s),
    normalizedGradientFamily_zero_of_leading p hp a b ell theta W hW0,
    gradientPerturbationField_zero p hp n a b ell theta W e t v hW0, hDJq s]

end

end WeightedCalderon.Profile
