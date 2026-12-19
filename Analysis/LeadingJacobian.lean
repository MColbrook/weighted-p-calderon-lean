module

public import CoordinateOrientation
public import CoordinateAverage

/-!
# Actual positive Jacobians of the leading and corrected maps

The Euclidean derivative is proved directly from the source coordinate
formulas. Its triangular homotopy is invertible throughout [0,1], which
fixes the positive sign of its actual determinant in every dimension.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Function
open scoped ContDiff

noncomputable section

def waveTriangularCLM (n : ℕ) (u v : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  ContinuousLinearMap.id ℝ _ + u •
    (waveCoordinate (1 : Fin (n + 2))).smulRight (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0) +
      (v - 1) • (waveCoordinate (1 : Fin (n + 2))).smulRight
        (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1)

theorem waveTriangularCLM_injective (n : ℕ) (u v : ℝ) (hv : v ≠ 0) :
    Injective (waveTriangularCLM n u v) := by
  classical
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro he
    have he' := congrArg Fin.val he
    norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at he'
  intro x y heq
  have hsecond := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 1) heq
  simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, h01, Ne.symm h01] at hsecond
  have hxy : x 1 = y 1 := mul_left_cancel₀ hv (by nlinarith [hsecond])
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z i) heq
  simp only [waveTriangularCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    waveCoordinate_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
  rw [hxy] at hi
  linarith

theorem waveTriangularCLM_det_ne_zero (n : ℕ) (u v : ℝ) (hv : v ≠ 0) :
    (waveTriangularCLM n u v).det ≠ 0 := by
  have hi := waveTriangularCLM_injective n u v hv
  let e : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    ContinuousLinearEquiv.ofBijective (waveTriangularCLM n u v)
      (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  exact e.toLinearEquiv.isUnit_det'.ne_zero

theorem waveTriangularCLM_det_pos (n : ℕ) (u v : ℝ) (hv : 0 < v) :
    0 < (waveTriangularCLM n u v).det := by
  let f : ℝ → ℝ := fun t => (waveTriangularCLM n (t * u) (1 + t * (v - 1))).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp (by
    unfold waveTriangularCLM
    fun_prop)
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    apply waveTriangularCLM_det_ne_zero
    have hpos : 0 < 1 + t * (v - 1) := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        nlinarith [ht.2, mul_pos htpos hv]
    exact hpos.ne'
  have hf0 : f 0 = 1 := by
    have hzero : waveTriangularCLM n (0 * u) (1 + 0 * (v - 1)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
      apply ContinuousLinearMap.ext
      intro z
      ext i
      simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
    change (waveTriangularCLM n (0 * u) (1 + 0 * (v - 1))).det = 1
    rw [hzero]
    change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) = 1
    exact LinearMap.det_id
  have hf1 : f 1 = (waveTriangularCLM n u v).det := by simp [f]
  rw [← hf1]
  by_contra hpos
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hpos, by rw [hf0]; norm_num⟩)
  exact hne t ht hzero

theorem scaled_waveCoordinate_hasFDerivAt {ι : Type} [Fintype ι]
    (i : ι) (f : ℝ → ℝ) (f' h : ℝ) (hh : h ≠ 0) (x : EuclideanSpace ℝ ι)
    (hf : HasDerivAt f f' (x i / h)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι => h * f (y i / h))
      (f' • waveCoordinate i) x := by
  have hf' : HasDerivAt f f' (waveCoordinate i x / h) := by simpa only [waveCoordinate_apply] using hf
  have hd := (hf'.comp_hasFDerivAt x (waveCoordinate_div_hasFDerivAt i h x)).const_mul h
  simp only [waveCoordinate_apply] at hd
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hh]

theorem euclideanFlatten_eq_triangular_formula (n : ℕ) (p : ℝ) (hp : 1 < p) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    euclideanFlatten n p hp h x = x +
      (h * flattenShift p hp (x 1 / h)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0 +
      (h * flattenPhase p hp (x 1 / h) - x 1) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1 := by
  classical
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  · have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      simpa using hv
    have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro he
      have hv := congrArg Fin.val he
      norm_num [Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      h0, h1, Ne.symm h0, Ne.symm h1]

theorem euclideanFlatten_hasFDerivAt (n : ℕ) (p : ℝ) (hp : 1 < p)
    (h : ℝ) (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    HasFDerivAt (euclideanFlatten n p hp h)
      (waveTriangularCLM n (deriv (flattenShift p hp) (x 1 / h))
        (deriv (flattenPhase p hp) (x 1 / h))) x := by
  have hφ := scaled_waveCoordinate_hasFDerivAt 1 (flattenShift p hp) _ h hh x
    (((flattenShift_contDiff p hp).differentiable (by simp) _).hasDerivAt)
  have hψ := scaled_waveCoordinate_hasFDerivAt 1 (flattenPhase p hp) _ h hh x
    (((flattenPhase_contDiff p hp).differentiable (by simp) _).hasDerivAt)
  have hd := ((hasFDerivAt_id x).add (hφ.smul_const (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0))).add
    ((hψ.sub (waveCoordinate (1 : Fin (n + 2))).hasFDerivAt).smul_const
      (EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1))
  simp only [Pi.add_def, Pi.sub_def, id_eq, waveCoordinate_apply] at hd
  rw [show euclideanFlatten n p hp h = (fun y => y +
      (h * flattenShift p hp (y 1 / h)) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0 +
      (h * flattenPhase p hp (y 1 / h) - y 1) • EuclideanSpace.basisFun (Fin (n + 2)) ℝ 1) from
        funext (euclideanFlatten_eq_triangular_formula n p hp h)]
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp [waveTriangularCLM, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem euclideanFlatten_det_pos (n : ℕ) (p : ℝ) (hp : 1 < p)
    (h : ℝ) (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    0 < (fderiv ℝ (euclideanFlatten n p hp h) x).det := by
  rw [(euclideanFlatten_hasFDerivAt n p hp h hh x).fderiv]
  exact waveTriangularCLM_det_pos n _ _ (flattenPhase_deriv_pos p hp _)

theorem correctedFlatten_det_pos (n : ℕ) (p : ℝ) (hp : 1 < p)
    (ell theta : EuclideanSpace ℝ (Fin (n + 2)) × ℝ → ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (h : ℝ) (hh : h ≠ 0) (hsmall : |h| < C.radius)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    0 < (fderiv ℝ (correctedFlatten n p hp h ell theta) x).det := by
  have hd := (euclideanFlatten_hasFDerivAt n p hp h hh (correctedSlowMap h 0 1 ell theta x)).comp x
    (correctedSlowMap_hasFDerivAt h 0 1 ell theta C.ell_smooth C.theta_smooth x)
  have hd' : HasFDerivAt (correctedFlatten n p hp h ell theta)
      ((fderiv ℝ (euclideanFlatten n p hp h) (correctedSlowMap h 0 1 ell theta x)).comp
        (fderiv ℝ (correctedSlowMap h 0 1 ell theta) x)) x := by
    rw [(euclideanFlatten_hasFDerivAt n p hp h hh _).fderiv,
      (correctedSlowMap_hasFDerivAt h 0 1 ell theta C.ell_smooth C.theta_smooth x).fderiv]
    convert! hd using 1
  rw [hd'.fderiv]
  change 0 < LinearMap.det ((fderiv ℝ (euclideanFlatten n p hp h) (correctedSlowMap h 0 1 ell theta x)).toLinearMap.comp
    (fderiv ℝ (correctedSlowMap h 0 1 ell theta) x).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (euclideanFlatten_det_pos n p hp h hh _) (C.correctedSlowMap_det_pos h hsmall x)

end

end WeightedCalderon.Profile
