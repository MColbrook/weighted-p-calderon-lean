module

public import SmallPerturbation

/-!
# Actual corrected slow coordinates from the finite approximation

The small derivative bound is proved from global smoothness and compact
slow support of the actual polynomial coefficient families. A global
smooth inverse and uniform bilipschitz constants then follow from the
constructed contraction inverse. Source equation (5.5), map G_h.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def slowCoordinatePerturbation (h : ℝ) (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := h • slowCorrectionFamily a b ell theta (x, h)

def correctedSlowMap (h : ℝ) (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := x + slowCoordinatePerturbation h a b ell theta x

theorem slowCoordinatePerturbation_contDiff (h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) :
    ContDiff ℝ ∞ (slowCoordinatePerturbation h a b ell theta) := by
  have hH := slowCorrectionFamily_contDiff a b ell theta hell htheta
  have hslice : ContDiff ℝ ∞ (fun x => slowCorrectionFamily a b ell theta (x, h)) := by
    convert! hH.comp (contDiff_id.prodMk contDiff_const) using 1
  have hc : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ ι => h) := contDiff_const
  have hscaled : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ ι => h • slowCorrectionFamily a b ell theta (x, h)) := by
    simpa only [Pi.smul_def] using! hc.smul hslice
  exact hscaled

theorem slowCoordinatePerturbation_hasFDerivAt (h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (slowCoordinatePerturbation h a b ell theta)
      (h • Parametric.partialFirst (slowCorrectionFamily a b ell theta) (x, h)) x := by
  convert! (Parametric.partialFirst_hasFDerivAt _
    (slowCorrectionFamily_contDiff a b ell theta hell htheta) x h).const_smul h using 1

theorem correctedSlowMap_hasFDerivAt (h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (correctedSlowMap h a b ell theta)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
        h • Parametric.partialFirst (slowCorrectionFamily a b ell theta) (x, h)) x := by
  convert! (hasFDerivAt_id x).add (slowCoordinatePerturbation_hasFDerivAt h a b ell theta hell htheta x) using 1

structure SlowCoordinateControl (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  ell_smooth : ContDiff ℝ ∞ ell
  theta_smooth : ContDiff ℝ ∞ theta
  derivative_bound : ∀ h : ℝ, |h| < radius → ∀ x : EuclideanSpace ℝ ι,
    ‖fderiv ℝ (slowCoordinatePerturbation h a b ell theta) x‖ ≤ (1 / 2 : ℝ)

theorem exists_slowCoordinateControl (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (hellc : HasUniformCompactSlowSupport ell) (hthetac : HasUniformCompactSlowSupport theta) :
    Nonempty (SlowCoordinateControl a b ell theta) := by
  have hH := slowCorrectionFamily_contDiff a b ell theta hell htheta
  have hHc := slowCorrectionFamily_compact_slow_support a b ell theta hellc hthetac
  obtain ⟨C, hC, hbound⟩ := exists_uniform_partialFirst_norm_bound _ hH hHc
  let ε : ℝ := min 1 (1 / (2 * (C + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  refine ⟨⟨ε, hε, hell, htheta, ?_⟩⟩
  intro h hh x
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhC : |h| < 1 / (2 * (C + 1)) := lt_of_lt_of_le hh (min_le_right _ _)
  have hprod : |h| * (2 * (C + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hhC
  rw [(slowCoordinatePerturbation_hasFDerivAt h a b ell theta hell htheta x).fderiv,
    norm_smul, Real.norm_eq_abs]
  have hb := mul_le_mul_of_nonneg_left (hbound x h hh1) (abs_nonneg h)
  nlinarith [abs_nonneg h]

theorem exists_finite_slowCoordinateControl {T : ℝ} (d : SmoothProfileCoefficients ι T)
    (M : ℕ) (a b : ι) :
    Nonempty (SlowCoordinateControl a b (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)) :=
  exists_slowCoordinateControl a b _ _ (finiteAmplitudeFamily_contDiff d.ell d.ell_smooth M)
    (finiteAmplitudeFamily_contDiff d.theta d.theta_smooth M)
    (finiteAmplitudeFamily_compact_slow_support d.ell d.ell_compact M)
    (finiteAmplitudeFamily_compact_slow_support d.theta d.theta_compact M)

namespace SlowCoordinateControl

variable {a b : ι} {ell theta : EuclideanSpace ℝ ι × ℝ → ℝ}

theorem perturbation_lipschitz (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius) :
    LipschitzWith (1 / 2) (slowCoordinatePerturbation h a b ell theta) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    ((slowCoordinatePerturbation_contDiff h a b ell theta C.ell_smooth C.theta_smooth).differentiable (by simp))
  intro x
  exact_mod_cast C.derivative_bound h hh x

def homeomorph (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius) :
    EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
  smallPerturbationHomeomorph (slowCoordinatePerturbation h a b ell theta) (C.perturbation_lipschitz h hh)

@[simp] theorem homeomorph_apply (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius)
    (x : EuclideanSpace ℝ ι) : C.homeomorph h hh x = correctedSlowMap h a b ell theta x := rfl

theorem homeomorph_contDiff (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius) :
    ContDiff ℝ ∞ (C.homeomorph h hh : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  smallPerturbationHomeomorph_contDiff _ _
    (slowCoordinatePerturbation_contDiff h a b ell theta C.ell_smooth C.theta_smooth)

theorem inverse_contDiff (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius) :
    ContDiff ℝ ∞ ((C.homeomorph h hh).symm : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  smallPerturbationHomeomorph_inverse_contDiff _ _
    (slowCoordinatePerturbation_contDiff h a b ell theta C.ell_smooth C.theta_smooth) (C.derivative_bound h hh)

theorem homeomorph_lipschitz (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius) :
    LipschitzWith 2 (C.homeomorph h hh) := addPerturbation_lipschitz _ (C.perturbation_lipschitz h hh)

theorem inverse_lipschitz (C : SlowCoordinateControl a b ell theta) (h : ℝ) (hh : |h| < C.radius) :
    LipschitzWith 2 (C.homeomorph h hh).symm :=
  addPerturbation_inverse_lipschitz _ (C.perturbation_lipschitz h hh) _ (C.homeomorph h hh).apply_symm_apply

end SlowCoordinateControl

end

end WeightedCalderon.Profile
