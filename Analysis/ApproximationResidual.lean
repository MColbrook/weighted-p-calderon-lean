module

public import ApproximationCalculus

/-!
# The actual nonlinear flux and normalized approximation residual

This derives the scalar flux factor and its derivative from the actual
ansatz, rather than assuming a relation between a formal residual and the
PDE. The weight is written as exp b, as in the proved compact-logarithm
extension of the original positive smooth weight.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem approximationPhase_contDiff (h : ℝ) (b : ι) (theta : EuclideanSpace ℝ ι → ℝ)
    (htheta : ContDiff ℝ ∞ theta) : ContDiff ℝ ∞ (approximationPhase h b theta) := by
  convert! ((waveCoordinate b).contDiff.div_const h).add htheta using 1

theorem approximationExponent_contDiff (h : ℝ) (a : ι) (ell : EuclideanSpace ℝ ι → ℝ)
    (hell : ContDiff ℝ ∞ ell) : ContDiff ℝ ∞ (approximationExponent h a ell) := by
  convert! ((waveCoordinate a).contDiff.div_const h).add hell using 1

theorem approximationWave_contDiff (h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (approximationWave h a b ell theta W) := by
  have hphase := approximationPhase_contDiff h b theta htheta
  have hexp := (approximationExponent_contDiff h a ell hell).exp
  convert! hexp.mul (hW.comp (contDiff_id.prodMk hphase)) using 1

def approximationFluxFactor (p h : ℝ) (a : ι)
    (logWeight ell : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (logWeight x) * (Real.exp (approximationExponent h a ell x) / h) ^ (p - 1)

theorem approximationFluxFactor_contDiff (p h : ℝ) (hh : 0 < h) (a : ι)
    (logWeight ell : EuclideanSpace ℝ ι → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell) :
    ContDiff ℝ ∞ (approximationFluxFactor p h a logWeight ell) := by
  have hr := ((approximationExponent_contDiff h a ell hell).exp).div_const h
  have hr0 : ∀ x, Real.exp (approximationExponent h a ell x) / h ≠ 0 :=
    fun x => div_ne_zero (ne_of_gt (Real.exp_pos _)) hh.ne'
  convert! hlog.exp.mul (hr.rpow_const_of_ne hr0) using 1

theorem approximationFluxFactor_hasFDerivAt (p h : ℝ) (hh : 0 < h) (a : ι)
    (logWeight ell : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hlog : DifferentiableAt ℝ logWeight x) (hell : DifferentiableAt ℝ ell x) :
    HasFDerivAt (approximationFluxFactor p h a logWeight ell)
      (approximationFluxFactor p h a logWeight ell x •
        (fderiv ℝ logWeight x + (p - 1) • (h⁻¹ • waveCoordinate a + fderiv ℝ ell x))) x := by
  let A := h⁻¹ • waveCoordinate a + fderiv ℝ ell x
  let r := Real.exp (approximationExponent h a ell x) / h
  have hA : HasFDerivAt (approximationExponent h a ell) A x := by
    convert! (waveCoordinate_div_hasFDerivAt a h x).add hell.hasFDerivAt using 1
  have hrpos : 0 < r := div_pos (Real.exp_pos _) hh
  have hr : HasFDerivAt (fun y => Real.exp (approximationExponent h a ell y) / h) (r • A) x := by
    have heq : (fun y => Real.exp (approximationExponent h a ell y) / h) =
        (fun y => h⁻¹ * Real.exp (approximationExponent h a ell y)) := by funext y; ring
    rw [heq]
    convert! hA.exp.const_mul h⁻¹ using 1
    ext v
    simp [r, smul_apply, smul_eq_mul, div_eq_mul_inv]
    <;> ring
  have hpow : r ^ (p - 2) * r = r ^ (p - 1) := by
    rw [← Real.rpow_add_one hrpos.ne']
    congr 1
    ring
  have hrpow : HasFDerivAt
      (fun y => (Real.exp (approximationExponent h a ell y) / h) ^ (p - 1))
      (((p - 1) * r ^ (p - 1)) • A) x := by
    convert! hr.rpow_const (p := p - 1) (Or.inl hrpos.ne') using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    rw [show p - 1 - 1 = p - 2 by ring, ← hpow]
    ring
  convert! hlog.hasFDerivAt.exp.mul hrpow using 1
  ext v
  simp only [approximationFluxFactor, A, r, smul_apply, smul_eq_mul, add_apply]
  ring

theorem approximationFluxFactor_eq_source (p h : ℝ) (hh : 0 < h) (a : ι)
    (logWeight ell : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    approximationFluxFactor p h a logWeight ell x / h =
      Real.exp (logWeight x) * Real.exp ((p - 1) * approximationExponent h a ell x) * h ^ (-p) := by
  have hpow : h ^ (p - 1) * h = h ^ p := by
    rw [← Real.rpow_add_one hh.ne']
    congr 1
    ring
  unfold approximationFluxFactor
  rw [Real.div_rpow (le_of_lt (Real.exp_pos _)) hh.le, ← Real.exp_mul]
  rw [show approximationExponent h a ell x * (p - 1) =
      (p - 1) * approximationExponent h a ell x by ring]
  calc
    _ = (Real.exp (logWeight x) * Real.exp ((p - 1) * approximationExponent h a ell x)) /
        (h ^ (p - 1) * h) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by rw [hpow, Real.rpow_neg hh.le]; rfl

/-- The literal weighted nonlinear flux of the literal ansatz equals its
derived scalar factor times the actual normalized flux, globally. -/
theorem flux_gradient_approximationWave (p h : ℝ) (hh : 0 < h) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) :
    (fun x => flux p (Real.exp (logWeight x)) (gradient (approximationWave h a b ell theta W) x)) =
      fun x => approximationFluxFactor p h a logWeight ell x •
        normalizedApproximationFlux p h a b ell theta W (x, approximationPhase h b theta x) := by
  classical
  funext x
  rw [gradient_approximationWave h hh.ne' a b ell theta W x
    (hell.differentiable (by simp) x) (htheta.differentiable (by simp) x)
    (hW.differentiable (by simp) (x, approximationPhase h b theta x)),
    flux_smul_of_pos p (Real.exp (logWeight x)) _ _ (div_pos (Real.exp_pos _) hh)]
  simp only [approximationFluxFactor, normalizedApproximationFlux, flux, one_mul, smul_smul]
  congr 1
  ring

/-- Source equation (4.4), derived from the actual weighted nonlinear
flux, gradient and Euclidean divergence. The independent-variable
residual is the literal operator (4.5), not an assumed PDE bridge. -/
theorem divergence_flux_approximationWave (p h : ℝ) (hh : 0 < h) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) (x : EuclideanSpace ℝ ι)
    (hne : normalizedApproximationGradient h a b ell theta W (x, approximationPhase h b theta x) ≠ 0) :
    euclideanDivergence
      (fun y => flux p (Real.exp (logWeight y)) (gradient (approximationWave h a b ell theta W) y)) x =
      (approximationFluxFactor p h a logWeight ell x / h) *
        independentApproximationResidual p h a b logWeight ell theta W (x, approximationPhase h b theta x) := by
  classical
  rw [flux_gradient_approximationWave p h hh a b logWeight ell theta W hell htheta hW]
  let c := approximationFluxFactor p h a logWeight ell
  let F := normalizedApproximationFlux p h a b ell theta W
  let s := approximationPhase h b theta x
  have hc := approximationFluxFactor_hasFDerivAt p h hh a logWeight ell x
    (hlog.differentiable (by simp) x) (hell.differentiable (by simp) x)
  have hF : DifferentiableAt ℝ F (x, s) :=
    normalizedApproximationFlux_differentiableAt p h a b ell theta W hell htheta hW _ hne
  have hphase : HasFDerivAt (approximationPhase h b theta)
      (h⁻¹ • waveCoordinate b + fderiv ℝ theta x) x := by
    convert! (waveCoordinate_div_hasFDerivAt b h x).add
      (htheta.differentiable (by simp) x).hasFDerivAt using 1
  have hpull : DifferentiableAt ℝ (fun y => F (y, approximationPhase h b theta y)) x := by
    convert! (hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hphase)).differentiableAt using 1
  change euclideanDivergence (fun y => c y • F (y, approximationPhase h b theta y)) x = _
  rw [divergence_scalar_smul c _ x hc.differentiableAt hpull,
    divergence_phase_pullback h b theta F x (htheta.differentiable (by simp) x) hF]
  have hinner : ⟪gradient c x, F (x, s)⟫_ℝ = c x *
      (fderiv ℝ logWeight x (F (x, s)) + (p - 1) *
        (h⁻¹ * F (x, s) a + fderiv ℝ ell x (F (x, s)))) := by
    rw [inner_gradient_left, hc.fderiv]
    simp only [smul_apply, smul_eq_mul, add_apply, waveCoordinate_apply, c]
  rw [hinner]
  dsimp only [independentApproximationResidual]
  simp [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
    inner_gradient_left, fastVectorDerivative, c, F, s] <;> field_simp [hh.ne'] <;> ring

theorem divergence_flux_approximationWave_source (p h : ℝ) (hh : 0 < h) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) (x : EuclideanSpace ℝ ι)
    (hne : normalizedApproximationGradient h a b ell theta W (x, approximationPhase h b theta x) ≠ 0) :
    euclideanDivergence
      (fun y => flux p (Real.exp (logWeight y)) (gradient (approximationWave h a b ell theta W) y)) x =
      (Real.exp (logWeight x) * Real.exp ((p - 1) * approximationExponent h a ell x) * h ^ (-p)) *
        independentApproximationResidual p h a b logWeight ell theta W (x, approximationPhase h b theta x) := by
  rw [divergence_flux_approximationWave p h hh a b logWeight ell theta W hlog hell htheta hW x hne,
    approximationFluxFactor_eq_source p h hh a logWeight ell x]

def physicalNormalizedResidual (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  h ^ p * Real.exp (-logWeight x) * Real.exp (-((p - 1) * approximationExponent h a ell x)) *
    euclideanDivergence
      (fun y => flux p (Real.exp (logWeight y)) (gradient (approximationWave h a b ell theta W) y)) x

/-- The source's physically normalized residual is exactly the
independent residual evaluated at the actual fast phase. -/
theorem physicalNormalizedResidual_eq (p h : ℝ) (hh : 0 < h) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) (x : EuclideanSpace ℝ ι)
    (hne : normalizedApproximationGradient h a b ell theta W (x, approximationPhase h b theta x) ≠ 0) :
    physicalNormalizedResidual p h a b logWeight ell theta W x =
      independentApproximationResidual p h a b logWeight ell theta W (x, approximationPhase h b theta x) := by
  unfold physicalNormalizedResidual
  rw [divergence_flux_approximationWave_source p h hh a b logWeight ell theta W hlog hell htheta hW x hne]
  have hpow : h ^ p * h ^ (-p) = 1 := by rw [← Real.rpow_add hh]; simp
  have hexp (r : ℝ) : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  calc
    _ = (h ^ p * h ^ (-p)) * (Real.exp (-logWeight x) * Real.exp (logWeight x)) *
        (Real.exp (-((p - 1) * approximationExponent h a ell x)) *
          Real.exp ((p - 1) * approximationExponent h a ell x)) *
        independentApproximationResidual p h a b logWeight ell theta W (x, approximationPhase h b theta x) := by ring
    _ = _ := by rw [hpow, hexp, hexp]; ring

end

end WeightedCalderon.Profile
