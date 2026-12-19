module

public import CorrectedSlowCoordinates
public import EuclideanFlatten

/-!
# Actual corrected flattening map and transformed finite ansatz

Source equations (5.5), (5.9), (5.11), and (6.1). The global inverse is
the composition of two constructed global smooth inverses. The phase and
amplitude identities are exact for the actual finite ansatz.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

section Coordinates

variable {ι : Type} [Fintype ι]

theorem correctedSlowMap_first (h : ℝ) (a b : ι) (hab : a ≠ b)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    correctedSlowMap h a b ell theta x a = x a + h * ell (x, h) := by
  classical
  simp [correctedSlowMap, slowCoordinatePerturbation, slowCorrectionFamily,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hab, hab.symm]

theorem correctedSlowMap_second (h : ℝ) (a b : ι) (hab : a ≠ b)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    correctedSlowMap h a b ell theta x b = x b + h * theta (x, h) := by
  classical
  simp [correctedSlowMap, slowCoordinatePerturbation, slowCorrectionFamily,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hab, hab.symm]

theorem correctedSlowMap_transverse (h : ℝ) (a b i : ι) (hia : i ≠ a) (hib : i ≠ b)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    correctedSlowMap h a b ell theta x i = x i := by
  classical
  simp [correctedSlowMap, slowCoordinatePerturbation, slowCorrectionFamily,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    hia, hib, hia.symm, hib.symm]

end Coordinates

def correctedFlatten (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  euclideanFlatten n p hp h (correctedSlowMap h 0 1 ell theta x)

def correctedFlattenHomeomorph (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₜ EuclideanSpace ℝ (Fin (n + 2)) :=
  (C.homeomorph h hsmall).trans (euclideanFlattenHomeomorph n p hp h hh)

@[simp] theorem correctedFlattenHomeomorph_apply (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    correctedFlattenHomeomorph n p hp ell theta C h hh hsmall x = correctedFlatten n p hp h ell theta x := rfl

def correctedFlattenInverse (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)) :=
  (correctedFlattenHomeomorph n p hp ell theta C h hh hsmall).symm

theorem correctedFlatten_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) :
    ContDiff ℝ ∞ (correctedFlatten n p hp h ell theta) := by
  convert! (euclideanFlatten_contDiff n p hp h).comp
    (contDiff_id.add (slowCoordinatePerturbation_contDiff h 0 1 ell theta hell htheta)) using 1

theorem correctedFlattenInverse_contDiff (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    ContDiff ℝ ∞ (correctedFlattenInverse n p hp ell theta C h hh hsmall) := by
  convert! (C.inverse_contDiff h hsmall).comp (euclideanFlattenInverse_contDiff n p hp h) using 1

theorem correctedFlatten_right_inverse (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    Function.RightInverse (correctedFlattenInverse n p hp ell theta C h hh hsmall)
      (correctedFlatten n p hp h ell theta) :=
  (correctedFlattenHomeomorph n p hp ell theta C h hh hsmall).right_inv

theorem correctedFlatten_left_inverse (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius) :
    Function.LeftInverse (correctedFlattenInverse n p hp ell theta C h hh hsmall)
      (correctedFlatten n p hp h ell theta) :=
  (correctedFlattenHomeomorph n p hp ell theta C h hh hsmall).left_inv

theorem correctedFlatten_hasFDerivAt (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    HasFDerivAt (correctedFlatten n p hp h ell theta)
      ((fderiv ℝ (euclideanFlatten n p hp h) (correctedSlowMap h 0 1 ell theta x)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 2))) +
          h • Parametric.partialFirst (slowCorrectionFamily 0 1 ell theta) (x, h))) x := by
  convert! ((euclideanFlatten_contDiff n p hp h).differentiable (by simp) _).hasFDerivAt.comp x
    (correctedSlowMap_hasFDerivAt h 0 1 ell theta hell htheta x) using 1

theorem correctedFlatten_second (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    correctedFlatten n p hp h ell theta x 1 =
      h * flattenPhase p hp (approximationPhase h 1 (amplitudeFamilyAt theta h) x) := by
  have hab : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
  have hs : correctedSlowMap h 0 1 ell theta x 1 / h =
      approximationPhase h 1 (amplitudeFamilyAt theta h) x := by
    rw [correctedSlowMap_second h 0 1 hab]
    simp only [approximationPhase, amplitudeFamilyAt, waveCoordinate_apply]
    field_simp [hh]
  rw [correctedFlatten, euclideanFlatten_second, hs]

theorem correctedFlatten_first (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : h ≠ 0)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    correctedFlatten n p hp h ell theta x 0 = x 0 + h * ell (x, h) +
      h * flattenShift p hp (approximationPhase h 1 (amplitudeFamilyAt theta h) x) := by
  have hab : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
  have hs : correctedSlowMap h 0 1 ell theta x 1 / h =
      approximationPhase h 1 (amplitudeFamilyAt theta h) x := by
    rw [correctedSlowMap_second h 0 1 hab]
    simp only [approximationPhase, amplitudeFamilyAt, waveCoordinate_apply]
    field_simp [hh]
  rw [correctedFlatten, euclideanFlatten_first, correctedSlowMap_first h 0 1 hab, hs]

theorem correctedFlatten_transverse (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    correctedFlatten n p hp h ell theta x i.succ.succ = x i.succ.succ := by
  rw [correctedFlatten, euclideanFlatten_transverse,
    correctedSlowMap_transverse h 0 1 i.succ.succ
      (by intro he; have hv := congrArg Fin.val he; simpa using hv)
      (by intro he; have hv := congrArg Fin.val he
          norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv)]

theorem correctedFlatten_inverse_phase (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    approximationPhase h 1 (amplitudeFamilyAt theta h) (correctedFlattenInverse n p hp ell theta C h hh hsmall y) =
      flattenInverse p (y 1 / h) := by
  let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
  have hx : correctedFlatten n p hp h ell theta x = y := correctedFlatten_right_inverse n p hp ell theta C h hh hsmall y
  have hsecond := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 1) hx
  rw [correctedFlatten_second n p hp h hh] at hsecond
  have hs : flattenPhase p hp (approximationPhase h 1 (amplitudeFamilyAt theta h) x) = y 1 / h := by
    apply (eq_div_iff hh).mpr
    simpa only [mul_comm] using hsecond
  calc
    _ = flattenInverse p (flattenPhase p hp (approximationPhase h 1 (amplitudeFamilyAt theta h) x)) :=
      (flattenInverse_phase p hp _).symm
    _ = _ := congrArg (flattenInverse p) hs

theorem correctedFlatten_transformed_amplitude (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (y : EuclideanSpace ℝ (Fin (n + 2))) :
    Real.exp (-(y 0 / h)) * approximationWave h 0 1 (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) W
      (correctedFlattenInverse n p hp ell theta C h hh hsmall y) =
      W (correctedFlattenInverse n p hp ell theta C h hh hsmall y, flattenInverse p (y 1 / h)) /
        phaseRadius p hp (flattenInverse p (y 1 / h)) := by
  let x := correctedFlattenInverse n p hp ell theta C h hh hsmall y
  have hx : correctedFlatten n p hp h ell theta x = y := correctedFlatten_right_inverse n p hp ell theta C h hh hsmall y
  have hs := correctedFlatten_inverse_phase n p hp ell theta C h hh hsmall y
  have hfirst := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 0) hx
  rw [correctedFlatten_first n p hp h hh, hs] at hfirst
  have hexp : -(y 0 / h) + approximationExponent h 0 (amplitudeFamilyAt ell h) x =
      -flattenShift p hp (flattenInverse p (y 1 / h)) := by
    simp only [approximationExponent, amplitudeFamilyAt, waveCoordinate_apply]
    field_simp [hh]
    linarith
  change Real.exp (-(y 0 / h)) * (Real.exp (approximationExponent h 0 (amplitudeFamilyAt ell h) x) *
      W (x, approximationPhase h 1 (amplitudeFamilyAt theta h) x)) = _
  rw [hs, ← mul_assoc, ← Real.exp_add, hexp]
  unfold flattenShift
  rw [Real.exp_neg, Real.exp_log (phaseRadius_pos p hp _)]
  simp [div_eq_mul_inv, mul_comm, x]

theorem correctedFlatten_uniform_bilipschitz (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta) :
    ∃ L D : NNReal, ∀ h : ℝ, ∀ hh : h ≠ 0, ∀ hsmall : |h| < C.radius,
      LipschitzWith L (correctedFlatten n p hp h ell theta) ∧
      LipschitzWith D (correctedFlattenInverse n p hp ell theta C h hh hsmall) := by
  obtain ⟨L, D, hbound⟩ := euclideanFlatten_uniform_bilipschitz n p hp
  refine ⟨L * 2, 2 * D, fun h hh hsmall => ?_⟩
  constructor
  · convert! ((hbound h hh).1).comp (C.homeomorph_lipschitz h hsmall) using 1
  · convert! (C.inverse_lipschitz h hsmall).comp ((hbound h hh).2) using 1

end

end WeightedCalderon.Profile
