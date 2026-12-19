module

public import ApproximationCoefficients

/-!
# Actual scaled derivatives after substitution of the fast phase

Every h∂_i becomes h∂_i+(δ_ib+h∂_i theta_h)∂_s. The
operator and all its finite iterates are jointly smooth and periodic.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

section DerivativePeriodicity

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_fastPeriodicFamily (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → G)
    (hF : ContDiff ℝ ∞ F) (T : ℝ) (hFp : IsFastPeriodicFamily T F) :
    IsFastPeriodicFamily T (fderiv ℝ F) := by
  let c : (EuclideanSpace ℝ ι × ℝ) × ℝ := ((0, T), 0)
  have heq : (fun z => F (z + c)) = F := by
    funext ⟨⟨x, s⟩, h⟩
    change F ((x + 0, s + T), h + 0) = F ((x, s), h)
    rw [add_zero, add_zero]
    exact hFp h x s
  intro h x s
  change fderiv ℝ F ((x, s + T), h) = fderiv ℝ F ((x, s), h)
  let z : (EuclideanSpace ℝ ι × ℝ) × ℝ := ((x, s), h)
  have hshift : HasFDerivAt (fun y : (EuclideanSpace ℝ ι × ℝ) × ℝ => y + c)
      (ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ ι × ℝ) × ℝ)) z :=
    (hasFDerivAt_id z).add_const c
  have hderiv := ((hF.differentiable (by simp) (z + c)).hasFDerivAt.comp z hshift)
  change HasFDerivAt (fun y => F (y + c)) _ z at hderiv
  rw [heq] at hderiv
  have hDF : fderiv ℝ F z = fderiv ℝ F (z + c) := by
    simpa only [ContinuousLinearMap.comp_id] using hderiv.fderiv
  have hc : z + c = ((x, s + T), h) := by ext <;> simp [z, c]
  rw [hc] at hDF
  exact hDF.symm

end DerivativePeriodicity

def scaledPhaseOperator (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (i : ι)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ := by
  classical
  exact z.2 * fderiv ℝ R z ((EuclideanSpace.basisFun ι ℝ i, 0), 0) +
    ((if i = b then 1 else 0) + z.2 * Parametric.partialFirst theta (z.1.1, z.2)
      (EuclideanSpace.basisFun ι ℝ i)) * fderiv ℝ R z ((0, 1), 0)

theorem scaledPhaseOperator_contDiff (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R) (i : ι) :
    ContDiff ℝ ∞ (scaledPhaseOperator b theta R i) := by
  classical
  have hDR : ContDiff ℝ ∞ (fderiv ℝ R) := hR.fderiv_right (by simp)
  have hslow : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      fderiv ℝ R z ((EuclideanSpace.basisFun ι ℝ i, 0), 0)) := hDR.clm_apply contDiff_const
  have hfast : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      fderiv ℝ R z ((0, 1), 0)) := hDR.clm_apply contDiff_const
  have hthetaD : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      Parametric.partialFirst theta (z.1.1, z.2) (EuclideanSpace.basisFun ι ℝ i)) :=
    ((Parametric.partialFirst_contDiff theta htheta).comp
      (contDiff_fst.fst.prodMk contDiff_snd)).clm_apply contDiff_const
  have hconst : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      (if i = b then (1 : ℝ) else 0)) := contDiff_const
  convert! (contDiff_snd.mul hslow).add ((hconst.add (contDiff_snd.mul hthetaD)).mul hfast) using 1

theorem scaledPhaseOperator_periodic (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (hR : ContDiff ℝ ∞ R)
    (T : ℝ) (hRp : IsFastPeriodicFamily T R) (i : ι) :
    IsFastPeriodicFamily T (scaledPhaseOperator b theta R i) := by
  classical
  intro h x s
  change scaledPhaseOperator b theta R i ((x, s + T), h) = scaledPhaseOperator b theta R i ((x, s), h)
  have hDF : fderiv ℝ R ((x, s + T), h) = fderiv ℝ R ((x, s), h) := by
    convert! fderiv_fastPeriodicFamily R hR T hRp h x s using 1
  unfold scaledPhaseOperator
  rw [hDF]

def phaseFamilyPullback (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (h : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  R ((x, approximationPhase h b (amplitudeFamilyAt theta h) x), h)

theorem phaseFamilyPullback_contDiff (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R) (h : ℝ) :
    ContDiff ℝ ∞ (phaseFamilyPullback b theta R h) := by
  have hth : ContDiff ℝ ∞ (amplitudeFamilyAt theta h) := by
    convert! htheta.comp (contDiff_id.prodMk contDiff_const) using 1
  convert! hR.comp ((contDiff_id.prodMk
    (approximationPhase_contDiff h b _ hth)).prodMk contDiff_const) using 1

theorem scaled_coordinateDerivative_phaseFamilyPullback
    (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R)
    (h : ℝ) (hh : h ≠ 0) (i : ι) (x : EuclideanSpace ℝ ι) :
    h * coordinateDerivative i (phaseFamilyPullback b theta R h) x =
      phaseFamilyPullback b theta (scaledPhaseOperator b theta R i) h x := by
  classical
  let s := approximationPhase h b (amplitudeFamilyAt theta h) x
  have hth := amplitudeFamilyAt_hasFDerivAt theta htheta x h
  have hphase : HasFDerivAt (approximationPhase h b (amplitudeFamilyAt theta h))
      (h⁻¹ • waveCoordinate b + Parametric.partialFirst theta (x, h)) x := by
    convert! (waveCoordinate_div_hasFDerivAt b h x).add hth using 1
  have hpair := ((hasFDerivAt_id x).prodMk hphase).prodMk (hasFDerivAt_const h x)
  have hcomp := (hR.differentiable (by simp) ((x, s), h)).hasFDerivAt.comp x hpair
  have hcomp' : HasFDerivAt (fun y => R ((y, approximationPhase h b (amplitudeFamilyAt theta h) y), h))
      ((fderiv ℝ R ((x, s), h)).comp
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
          (h⁻¹ • waveCoordinate b + Parametric.partialFirst theta (x, h))).prod 0)) x := by
    convert! hcomp using 1 <;> simp [Function.comp_def]
  have hdir (q : ℝ) : ((EuclideanSpace.basisFun ι ℝ i, q), (0 : ℝ)) =
      ((EuclideanSpace.basisFun ι ℝ i, 0), 0) + q • (((0 : EuclideanSpace ℝ ι), 1), 0) := by
    ext <;> simp
  unfold coordinateDerivative phaseFamilyPullback scaledPhaseOperator
  rw [hcomp'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, add_apply, smul_apply, smul_eq_mul]
  rw [hdir, map_add, map_smul]
  simp only [smul_eq_mul]
  by_cases hib : i = b
  · subst i
    simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply]
    <;> field_simp [hh] <;> ring
  · simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply, hib, Ne.symm hib]
    <;> ring

def iteratedCoordinateDerivative : List ι → (EuclideanSpace ℝ ι → ℝ) → EuclideanSpace ℝ ι → ℝ
  | [], f => f
  | i :: is, f => coordinateDerivative i (iteratedCoordinateDerivative is f)

theorem coordinateDerivative_contDiff (i : ι) (f : EuclideanSpace ℝ ι → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coordinateDerivative i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem iteratedCoordinateDerivative_contDiff (is : List ι) (f : EuclideanSpace ℝ ι → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iteratedCoordinateDerivative is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact coordinateDerivative_contDiff i _ ih

theorem coordinateDerivative_const_mul (i : ι) (c : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hf : DifferentiableAt ℝ f x) :
    coordinateDerivative i (fun y => c * f y) x = c * coordinateDerivative i f x := by
  unfold coordinateDerivative
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

def iteratedPhaseOperator (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) : List ι → (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ
  | [] => R
  | i :: is => scaledPhaseOperator b theta (iteratedPhaseOperator b theta R is) i

theorem iteratedPhaseOperator_contDiff (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R) (is : List ι) :
    ContDiff ℝ ∞ (iteratedPhaseOperator b theta R is) := by
  induction is with
  | nil => exact hR
  | cons i is ih => exact scaledPhaseOperator_contDiff b theta _ htheta ih i

theorem iteratedPhaseOperator_periodic (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R)
    (T : ℝ) (hRp : IsFastPeriodicFamily T R) (is : List ι) :
    IsFastPeriodicFamily T (iteratedPhaseOperator b theta R is) := by
  induction is with
  | nil => exact hRp
  | cons i is ih =>
    exact scaledPhaseOperator_periodic b theta _ (iteratedPhaseOperator_contDiff b theta R htheta hR is) T ih i

theorem scaled_iterated_coordinateDerivative_phaseFamilyPullback
    (b : ι) (theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (R : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (htheta : ContDiff ℝ ∞ theta) (hR : ContDiff ℝ ∞ R)
    (h : ℝ) (hh : h ≠ 0) (is : List ι) (x : EuclideanSpace ℝ ι) :
    h ^ is.length * iteratedCoordinateDerivative is (phaseFamilyPullback b theta R h) x =
      phaseFamilyPullback b theta (iteratedPhaseOperator b theta R is) h x := by
  induction is generalizing x with
  | nil => simp [iteratedCoordinateDerivative, iteratedPhaseOperator]
  | cons i is ih =>
    have hfun : (fun y => h ^ is.length * iteratedCoordinateDerivative is (phaseFamilyPullback b theta R h) y) =
        phaseFamilyPullback b theta (iteratedPhaseOperator b theta R is) h := funext ih
    have hd := congrArg (fun f : EuclideanSpace ℝ ι → ℝ => h * coordinateDerivative i f x) hfun
    have hiter := iteratedCoordinateDerivative_contDiff is _ (phaseFamilyPullback_contDiff b theta R htheta hR h)
    rw [coordinateDerivative_const_mul i (h ^ is.length) _ x (hiter.differentiable (by simp) x),
      scaled_coordinateDerivative_phaseFamilyPullback b theta _ htheta
        (iteratedPhaseOperator_contDiff b theta R htheta hR is) h hh i x] at hd
    convert! hd using 1
    simp only [List.length_cons, iteratedCoordinateDerivative, pow_succ]
    ring

theorem iteratedCoordinateDerivative_const_mul (is : List ι) (c : ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ ∞ f) :
    iteratedCoordinateDerivative is (fun x => c * f x) = fun x => c * iteratedCoordinateDerivative is f x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change coordinateDerivative i (iteratedCoordinateDerivative is (fun x => c * f x)) = _
    rw [ih]
    funext x
    exact coordinateDerivative_const_mul i c _ x
      ((iteratedCoordinateDerivative_contDiff is f hf).differentiable (by simp) x)

theorem iteratedCoordinateDerivative_congr_of_eventuallyEq (is : List ι)
    (f g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (heq : f =ᶠ[nhds x] g) :
    iteratedCoordinateDerivative is f =ᶠ[nhds x] iteratedCoordinateDerivative is g := by
  induction is with
  | nil => exact heq
  | cons i is ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun D : EuclideanSpace ℝ ι →L[ℝ] ℝ => D (EuclideanSpace.basisFun ι ℝ i)) hy

end

end WeightedCalderon.Profile
