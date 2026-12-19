module

public import ParametricInverse

/-!
# Actual joint smoothness of the corrected slow inverse family

The parameter inverse theorem is instantiated with the actual G_h,
constructed contraction inverse, and actual invertible derivative. The
identity G_h^-1(y)=y+h*Q(y,h) has a genuinely jointly smooth Q on the
open parameter strip, including h=0.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] {a b : ι} {ell theta : EuclideanSpace ℝ ι × ℝ → ℝ}

def correctedSlowMapFamily (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι := correctedSlowMap z.2 a b ell theta z.1

theorem correctedSlowMapFamily_contDiff (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) :
    ContDiff ℝ ∞ (correctedSlowMapFamily a b ell theta) := by
  have hH := slowCorrectionFamily_contDiff a b ell theta hell htheta
  convert! contDiff_fst.add (contDiff_snd.smul hH) using 1

namespace SlowCoordinateControl

def inverseFamily (C : SlowCoordinateControl a b ell theta) (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι := by
  classical
  exact if hz : |z.2| < C.radius then (C.homeomorph z.2 hz).symm z.1 else z.1

@[simp] theorem inverseFamily_apply (C : SlowCoordinateControl a b ell theta)
    (y : EuclideanSpace ℝ ι) (h : ℝ) (hh : |h| < C.radius) :
    C.inverseFamily (y, h) = (C.homeomorph h hh).symm y := by
  simp only [inverseFamily, dif_pos hh]

theorem inverseFamily_right (C : SlowCoordinateControl a b ell theta)
    (y : EuclideanSpace ℝ ι) (h : ℝ) (hh : |h| < C.radius) :
    correctedSlowMap h a b ell theta (C.inverseFamily (y, h)) = y := by
  rw [C.inverseFamily_apply y h hh]
  exact (C.homeomorph h hh).apply_symm_apply y

theorem inverseFamily_left (C : SlowCoordinateControl a b ell theta)
    (x : EuclideanSpace ℝ ι) (h : ℝ) (hh : |h| < C.radius) :
    C.inverseFamily (correctedSlowMap h a b ell theta x, h) = x := by
  rw [C.inverseFamily_apply _ h hh]
  exact (C.homeomorph h hh).symm_apply_apply x

theorem inverseFamily_contDiffAt (C : SlowCoordinateControl a b ell theta)
    (y : EuclideanSpace ℝ ι) (h : ℝ) (hh : |h| < C.radius) :
    ContDiffAt ℝ ∞ C.inverseFamily (y, h) := by
  let P := slowCoordinatePerturbation h a b ell theta
  let d := smallPerturbationDerivativeEquiv P (C.derivative_bound h hh) (C.inverseFamily (y, h))
  apply contDiffAt_parameter_inverse (correctedSlowMapFamily a b ell theta) C.inverseFamily
    (correctedSlowMapFamily_contDiff a b ell theta C.ell_smooth C.theta_smooth) C.radius
    (fun h hh => (C.homeomorph h hh).injective) (fun y h hh => C.inverseFamily_right y h hh) y h hh d
  change HasFDerivAt (fun x => x + P x) (d : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) _
  have hd := (hasFDerivAt_id (C.inverseFamily (y, h))).add
    (((slowCoordinatePerturbation_contDiff h a b ell theta C.ell_smooth C.theta_smooth).differentiable
      (by simp) (C.inverseFamily (y, h))).hasFDerivAt)
  simpa only [d, smallPerturbationDerivativeEquiv, ContinuousLinearEquiv.coe_ofBijective, Pi.add_def, id_eq] using! hd

def parameterStrip (C : SlowCoordinateControl a b ell theta) : Set (EuclideanSpace ℝ ι × ℝ) :=
  {z | |z.2| < C.radius}

theorem parameterStrip_isOpen (C : SlowCoordinateControl a b ell theta) : IsOpen C.parameterStrip :=
  isOpen_lt continuous_snd.abs continuous_const

theorem inverseFamily_contDiffOn (C : SlowCoordinateControl a b ell theta) :
    ContDiffOn ℝ ∞ C.inverseFamily C.parameterStrip :=
  fun z hz => (C.inverseFamily_contDiffAt z.1 z.2 hz).contDiffWithinAt

def inverseCorrectionFamily (C : SlowCoordinateControl a b ell theta)
    (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι :=
  -slowCorrectionFamily a b ell theta (C.inverseFamily z, z.2)

theorem inverseFamily_eq_id_add (C : SlowCoordinateControl a b ell theta)
    (y : EuclideanSpace ℝ ι) (h : ℝ) (hh : |h| < C.radius) :
    C.inverseFamily (y, h) = y + h • C.inverseCorrectionFamily (y, h) := by
  have hright := C.inverseFamily_right y h hh
  change C.inverseFamily (y, h) + h • slowCorrectionFamily a b ell theta (C.inverseFamily (y, h), h) = y at hright
  change C.inverseFamily (y, h) = y + h • (-slowCorrectionFamily a b ell theta (C.inverseFamily (y, h), h))
  calc
    _ = (C.inverseFamily (y, h) + h • slowCorrectionFamily a b ell theta (C.inverseFamily (y, h), h)) -
        h • slowCorrectionFamily a b ell theta (C.inverseFamily (y, h), h) := by abel
    _ = y - h • slowCorrectionFamily a b ell theta (C.inverseFamily (y, h), h) := by rw [hright]
    _ = _ := by simp only [sub_eq_add_neg, smul_neg]

theorem inverseCorrectionFamily_contDiffAt (C : SlowCoordinateControl a b ell theta)
    (y : EuclideanSpace ℝ ι) (h : ℝ) (hh : |h| < C.radius) :
    ContDiffAt ℝ ∞ C.inverseCorrectionFamily (y, h) := by
  have hH := slowCorrectionFamily_contDiff a b ell theta C.ell_smooth C.theta_smooth
  convert! (hH.contDiffAt.comp (y, h) ((C.inverseFamily_contDiffAt y h hh).prodMk contDiffAt_snd)).neg using 1

theorem inverseCorrectionFamily_contDiffOn (C : SlowCoordinateControl a b ell theta) :
    ContDiffOn ℝ ∞ C.inverseCorrectionFamily C.parameterStrip :=
  fun z hz => (C.inverseCorrectionFamily_contDiffAt z.1 z.2 hz).contDiffWithinAt

end SlowCoordinateControl

end

end WeightedCalderon.Profile
