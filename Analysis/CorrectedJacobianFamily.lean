module

public import LeadingJacobian
public import ParametricCompositionBounds

/-!
# Actual independent-variable Jacobian family of the corrected map

The factor J_0(s) DG_h(x) is a genuinely smooth periodic family, and is
proved equal to the actual Frechet derivative after phase substitution.
This family is the input to the genuine h quotient in the transformed
nonlinear coefficient; it is not prescribed Jacobian data.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

theorem flattenPhase_deriv_periodic (p : ℝ) (hp : 1 < p) :
    Function.Periodic (deriv (flattenPhase p hp)) (profilePeriod p) := by
  let f : ℝ → ℝ := fun s => flattenPhase p hp s - flattenScale p * s
  have hper : Function.Periodic f (profilePeriod p) := flattenPhase_averaged_periodic p hp
  have hD (s : ℝ) : HasDerivAt f (deriv (flattenPhase p hp) s - flattenScale p) s := by
    convert! (((flattenPhase_contDiff p hp).differentiable (by simp) s).hasDerivAt).sub
      ((hasDerivAt_id s).const_mul (flattenScale p)) using 1
    simp
  intro s
  have heq := deriv_periodic_vector f (profilePeriod p) hper s
  change deriv f (s + profilePeriod p) = deriv f s at heq
  rw [(hD _).deriv, (hD _).deriv] at heq
  linarith

theorem leadingJacobian_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ ∞ (fun s => waveTriangularCLM n (deriv (flattenShift p hp) s) (deriv (flattenPhase p hp) s)) := by
  have hφ : ContDiff ℝ ∞ (deriv (flattenShift p hp)) := (contDiff_infty_iff_deriv.mp (flattenShift_contDiff p hp)).2
  have hψ : ContDiff ℝ ∞ (deriv (flattenPhase p hp)) := (contDiff_infty_iff_deriv.mp (flattenPhase_contDiff p hp)).2
  have hfirst : ContDiff ℝ ∞ (fun s => deriv (flattenShift p hp) s •
      (waveCoordinate (1 : Fin (n + 2))).smulRight (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0)) :=
    hφ.smul contDiff_const
  have hsecond : ContDiff ℝ ∞ (fun s => (deriv (flattenPhase p hp) s - 1) •
      (waveCoordinate (1 : Fin (n + 2))).smulRight (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1)) :=
    (hψ.sub contDiff_const).smul contDiff_const
  simpa only [waveTriangularCLM, Pi.add_def] using! (contDiff_const.add hfirst).add hsecond

def correctedJacobianFamily (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (waveTriangularCLM n (deriv (flattenShift p hp) z.1.2) (deriv (flattenPhase p hp) z.1.2)).comp
    (ContinuousLinearMap.id ℝ _ + z.2 • Parametric.partialFirst (slowCorrectionFamily 0 1 ell theta) (z.1.1, z.2))

theorem correctedJacobianFamily_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) :
    ContDiff ℝ ∞ (correctedJacobianFamily n p hp ell theta) := by
  have hslow := Parametric.partialFirst_contDiff (slowCorrectionFamily 0 1 ell theta)
    (slowCorrectionFamily_contDiff 0 1 ell theta hell htheta)
  have hpair : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ => (z.1.1, z.2)) :=
    contDiff_fst.fst.prodMk contDiff_snd
  have hDG : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 2))) +
        z.2 • Parametric.partialFirst (slowCorrectionFamily 0 1 ell theta) (z.1.1, z.2)) :=
    contDiff_const.add (contDiff_snd.smul (hslow.comp hpair))
  convert! ((leadingJacobian_contDiff n p hp).comp contDiff_fst.snd).clm_comp hDG using 1

theorem correctedJacobianFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) :
    IsFastPeriodicFamily (profilePeriod p) (correctedJacobianFamily n p hp ell theta) := by
  intro h x s
  have hφ := deriv_periodic_vector (flattenShift p hp) (profilePeriod p) (flattenShift_periodic p hp) s
  have hψ := flattenPhase_deriv_periodic p hp s
  change deriv (flattenShift p hp) (s + profilePeriod p) = deriv (flattenShift p hp) s at hφ
  change deriv (flattenPhase p hp) (s + profilePeriod p) = deriv (flattenPhase p hp) s at hψ
  change (waveTriangularCLM n (deriv (flattenShift p hp) (s + profilePeriod p))
      (deriv (flattenPhase p hp) (s + profilePeriod p))).comp _ = _
  rw [hφ, hψ]
  rfl

theorem correctedFlatten_fderiv_eq_family (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (h : ℝ) (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (correctedFlatten n p hp h ell theta) x = correctedJacobianFamily n p hp ell theta
      ((x, approximationPhase h 1 (amplitudeFamilyAt theta h) x), h) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
  have hs : correctedSlowMap h 0 1 ell theta x 1 / h =
      approximationPhase h 1 (amplitudeFamilyAt theta h) x := by
    rw [correctedSlowMap_second h 0 1 h01]
    simp only [approximationPhase, amplitudeFamilyAt, waveCoordinate_apply]
    field_simp [hh]
    <;> ring
  rw [(correctedFlatten_hasFDerivAt n p hp h ell theta hell htheta x).fderiv,
    (euclideanFlatten_hasFDerivAt n p hp h hh _).fderiv, hs]
  rfl

theorem pulledJacobian_eq_family (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh hsmall y) =
      correctedJacobianFamily n p hp ell theta
        ((correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)), h) := by
  rw [correctedFlatten_fderiv_eq_family n p hp ell theta C.ell_smooth C.theta_smooth h hh,
    correctedFlatten_inverse_phase]

def correctedJacobianEntryFamily (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (i j : Fin (n + 2))
    (z : (EuclideanSpace ℝ (Fin (n + 2)) × ℝ) × ℝ) : ℝ :=
  correctedJacobianFamily n p hp ell theta z (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i

theorem correctedJacobianEntryFamily_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (i j : Fin (n + 2)) :
    ContDiff ℝ ∞ (correctedJacobianEntryFamily n p hp ell theta i j) := by
  have hrow : ContDiff ℝ ∞ (fun z => correctedJacobianFamily n p hp ell theta z
      (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j)) :=
    (correctedJacobianFamily_contDiff n p hp ell theta hell htheta).clm_apply contDiff_const
  convert! (waveCoordinate i).contDiff.comp hrow using 1
  funext z
  simp [correctedJacobianEntryFamily]

theorem correctedJacobianEntryFamily_periodic (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (i j : Fin (n + 2)) :
    IsFastPeriodicFamily (profilePeriod p) (correctedJacobianEntryFamily n p hp ell theta i j) := by
  intro h x s
  exact congrArg (fun L : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) =>
    L (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) (correctedJacobianFamily_periodic n p hp ell theta h x s)

theorem pulledJacobian_entry_scaled_bounds (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (i j : Fin (n + 2))
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < C.radius ∧ ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius,
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (fun z => fderiv ℝ (correctedFlatten n p hp h ell theta)
              (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z)
              (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) y| ≤ B := by
  obtain ⟨δ, hδ, hδR, hbound⟩ := inverseComposedParametric_uniform_scaled_derivatives n p hp ell theta C
    (correctedJacobianEntryFamily n p hp ell theta i j)
    (correctedJacobianEntryFamily_contDiff n p hp ell theta C.ell_smooth C.theta_smooth i j)
    (correctedJacobianEntryFamily_periodic n p hp ell theta i j) K hK
  refine ⟨δ, hδ, hδR, fun r => ?_⟩
  obtain ⟨B, hB, hBbound⟩ := hbound r
  refine ⟨B, hB, fun h hh hhδ hsmall k hk is y hy => ?_⟩
  have hfun : (fun z => fderiv ℝ (correctedFlatten n p hp h ell theta)
      (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z)
      (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) =
      fun z => correctedJacobianEntryFamily n p hp ell theta i j
        ((correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall z, flattenInverse p (z 1 / h)), h) := by
    funext z
    rw [pulledJacobian_eq_family]
    rfl
  rw [hfun]
  exact hBbound h hh hhδ hsmall k hk is y hy

end

end WeightedCalderon.Profile
