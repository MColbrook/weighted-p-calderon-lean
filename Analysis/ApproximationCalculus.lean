module

public import ApproximationOperators
public import EuclideanWaveFlux
public import SmoothDivision

/-!
# Actual smoothness and Euclidean calculus for the approximation residual

All derivatives are Mathlib Fréchet derivatives or gradients. In
particular, derivative regularity and the divergence product rule are
proved here rather than assumed in the residual calculation.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

section ProductDerivative

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasFDerivAt_slowSlice (F : E × ℝ → G) (x : E) (s : ℝ)
    (hF : DifferentiableAt ℝ F (x, s)) :
    HasFDerivAt (fun y => F (y, s))
      ((fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have hi : HasFDerivAt (fun y : E => (y, s)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
    convert! ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt (x := x)).add_const (0, s) using 1
    ext <;> simp
  convert! hF.hasFDerivAt.comp x hi using 1

theorem hasDerivAt_fastSlice (F : E × ℝ → G) (x : E) (s : ℝ)
    (hF : DifferentiableAt ℝ F (x, s)) :
    HasDerivAt (fun r => F (x, r)) (fderiv ℝ F (x, s) (0, 1)) s := by
  have hi : HasDerivAt (fun r : ℝ => (x, r)) (0, 1) s := by
    convert! ((ContinuousLinearMap.inr ℝ E ℝ).hasDerivAt (x := s)).add_const (x, 0) using 1
    ext <;> simp
  convert! hF.hasFDerivAt.comp_hasDerivAt s hi using 1

theorem fderiv_pair_split (F : E × ℝ → G) (x : E) (s : ℝ)
    (hF : DifferentiableAt ℝ F (x, s)) (v : E) (t : ℝ) :
    fderiv ℝ F (x, s) (v, t) =
      fderiv ℝ (fun y => F (y, s)) x v + t • deriv (fun r => F (x, r)) s := by
  rw [(hasFDerivAt_slowSlice F x s hF).fderiv, (hasDerivAt_fastSlice F x s hF).deriv,
    ContinuousLinearMap.comp_apply]
  have heq : (v, t) = (v, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
  rw [heq, map_add, map_smul]
  rfl

def fastVectorDerivative (F : E × ℝ → G) (z : E × ℝ) : G := deriv (fun s => F (z.1, s)) z.2

theorem fastVectorDerivative_contDiff (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fastVectorDerivative F) := by
  have heq : fastVectorDerivative F = Approximation.partialParameter F := by
    funext z
    exact (hasDerivAt_fastSlice F z.1 z.2 (hF.differentiable (by simp) z)).deriv
  rw [heq]
  exact Approximation.partialParameter_contDiff F hF

end ProductDerivative

variable {ι : Type} [Fintype ι]

theorem gradient_contDiff (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.contDiff.comp (hf.fderiv_right (by simp))

theorem slowProfileGradient_contDiff (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (slowProfileGradient W) := by
  have heq : slowProfileGradient W = fun z =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (Parametric.partialFirst W z) := by
    funext z
    unfold slowProfileGradient gradient
    rw [(Parametric.partialFirst_hasFDerivAt W hW z.1 z.2).fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.contDiff.comp
    (Parametric.partialFirst_contDiff W hW)

theorem normalizedApproximationGradient_contDiff (h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (normalizedApproximationGradient h a b ell theta W) := by
  have hs := fastVectorDerivative_contDiff W hW
  have hg := slowProfileGradient_contDiff W hW
  have he : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => gradient ell z.1) :=
    (gradient_contDiff ell hell).comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => gradient theta z.1) :=
    (gradient_contDiff theta htheta).comp contDiff_fst
  have ha : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => W z • EuclideanSpace.basisFun ι ℝ a) :=
    hW.smul contDiff_const
  have hb : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ =>
      fastVectorDerivative W z • EuclideanSpace.basisFun ι ℝ b) := hs.smul contDiff_const
  have hr : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ =>
      h • (slowProfileGradient W z + W z • gradient ell z.1 +
        fastVectorDerivative W z • gradient theta z.1)) := by
    have hc : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ ι × ℝ => h) := contDiff_const
    convert! hc.smul ((hg.add (hW.smul he)).add (hs.smul ht)) using 1
  convert! (ha.add hb).add hr using 1

theorem normalizedApproximationFlux_differentiableAt (p h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (z : EuclideanSpace ℝ ι × ℝ) (hne : normalizedApproximationGradient h a b ell theta W z ≠ 0) :
    DifferentiableAt ℝ (normalizedApproximationFlux p h a b ell theta W) z := by
  exact (hasFDerivAt_flux p 1 _ hne).differentiableAt.comp z
    ((normalizedApproximationGradient_contDiff h a b ell theta W hell htheta hW).differentiable (by simp) z)

theorem sum_coordinateDerivative_mul_gradient
    (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    (∑ i : ι, coordinateDerivative i f x * v i) = ⟪gradient f x, v⟫_ℝ := by
  calc
    _ = ⟪gradient f x, ∑ i : ι, v i • EuclideanSpace.basisFun ι ℝ i⟫_ℝ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right, inner_gradient_left]
      unfold coordinateDerivative
      ring
    _ = _ := by
      congr 1
      simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun ι ℝ).sum_repr v

theorem hasFDerivAt_component (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (hF : DifferentiableAt ℝ F x) (i : ι) :
    HasFDerivAt (fun y => F y i) ((waveCoordinate i).comp (fderiv ℝ F x)) x := by
  have heq : (fun y => F y i) = waveCoordinate i ∘ F := by funext y; simp
  rw [heq]
  exact (waveCoordinate i).hasFDerivAt.comp x hF.hasFDerivAt

theorem fderiv_component (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (hF : DifferentiableAt ℝ F x) (i : ι) :
    fderiv ℝ (fun y => F y i) x = (waveCoordinate i).comp (fderiv ℝ F x) :=
  (hasFDerivAt_component F x hF i).fderiv

/-- Actual Euclidean divergence product rule, with an arbitrary vector
field, not only the two-dimensional leading wave. -/
theorem divergence_scalar_smul (c : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (hc : DifferentiableAt ℝ c x) (hF : DifferentiableAt ℝ F x) :
    euclideanDivergence (fun y => c y • F y) x =
      ⟪gradient c x, F x⟫_ℝ + c x * euclideanDivergence F x := by
  have hcoord (i : ι) :
      fderiv ℝ (fun y => (c y • F y) i) x (EuclideanSpace.basisFun ι ℝ i) =
        coordinateDerivative i c x * F x i +
          c x * fderiv ℝ (fun y => F y i) x (EuclideanSpace.basisFun ι ℝ i) := by
    have heq : (fun y => (c y • F y) i) = fun y => c y * F y i := by
      funext y
      simp [PiLp.smul_apply, smul_eq_mul]
    have hd : fderiv ℝ (fun y => c y * F y i) x =
        c x • ((waveCoordinate i).comp (fderiv ℝ F x)) + F x i • fderiv ℝ c x := by
      convert! (hc.hasFDerivAt.mul (hasFDerivAt_component F x hF i)).fderiv using 1
    rw [heq, hd]
    simp only [add_apply, smul_apply, smul_eq_mul, coordinateDerivative,
      (hasFDerivAt_component F x hF i).fderiv]
    ring
  unfold euclideanDivergence
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, sum_coordinateDerivative_mul_gradient, Finset.mul_sum]

theorem sum_waveCoordinate_basis (b : ι) (v : EuclideanSpace ℝ ι) :
    (∑ i : ι, waveCoordinate b (EuclideanSpace.basisFun ι ℝ i) * v i) = v b := by
  classical
  simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply]

/-- Actual divergence after slow/fast phase substitution. Every transverse
coordinate is included in the Euclidean trace and gradient term. -/
theorem divergence_phase_pullback (h : ℝ) (b : ι) (theta : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (htheta : DifferentiableAt ℝ theta x)
    (hF : DifferentiableAt ℝ F (x, approximationPhase h b theta x)) :
    euclideanDivergence (fun y => F (y, approximationPhase h b theta y)) x =
      euclideanDivergence (fun y => F (y, approximationPhase h b theta x)) x +
      fastVectorDerivative F (x, approximationPhase h b theta x) b / h +
      ⟪gradient theta x, fastVectorDerivative F (x, approximationPhase h b theta x)⟫_ℝ := by
  let s := approximationPhase h b theta x
  have hphase : HasFDerivAt (approximationPhase h b theta)
      (h⁻¹ • waveCoordinate b + fderiv ℝ theta x) x := by
    convert! (waveCoordinate_div_hasFDerivAt b h x).add htheta.hasFDerivAt using 1
  have hpair := (hasFDerivAt_id x).prodMk hphase
  have hcomp : HasFDerivAt (fun y => F (y, approximationPhase h b theta y))
      ((fderiv ℝ F (x, s)).comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
        (h⁻¹ • waveCoordinate b + fderiv ℝ theta x))) x := by
    convert! hF.hasFDerivAt.comp x hpair using 1
  have hslow := hasFDerivAt_slowSlice F x s hF
  have hcoord (i : ι) :
      fderiv ℝ (fun y => F (y, approximationPhase h b theta y) i) x (EuclideanSpace.basisFun ι ℝ i) =
        fderiv ℝ (fun y => F (y, s) i) x (EuclideanSpace.basisFun ι ℝ i) +
        (h⁻¹ * waveCoordinate b (EuclideanSpace.basisFun ι ℝ i) + coordinateDerivative i theta x) *
          fastVectorDerivative F (x, s) i := by
    rw [fderiv_component _ x hcomp.differentiableAt i, fderiv_component _ x hslow.differentiableAt i,
      hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply, smul_apply, smul_eq_mul, waveCoordinate_apply]
    rw [fderiv_pair_split F x s hF]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fastVectorDerivative, coordinateDerivative]
  have hsum : (∑ i : ι,
      (h⁻¹ * waveCoordinate b (EuclideanSpace.basisFun ι ℝ i) + coordinateDerivative i theta x) *
        fastVectorDerivative F (x, s) i) =
      fastVectorDerivative F (x, s) b / h + ⟪gradient theta x, fastVectorDerivative F (x, s)⟫_ℝ := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ i : ι, h⁻¹ * waveCoordinate b (EuclideanSpace.basisFun ι ℝ i) *
        fastVectorDerivative F (x, s) i) = fastVectorDerivative F (x, s) b / h := by
      calc
        _ = h⁻¹ * ∑ i : ι, waveCoordinate b (EuclideanSpace.basisFun ι ℝ i) *
            fastVectorDerivative F (x, s) i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [sum_waveCoordinate_basis]; ring
    rw [hfirst, sum_coordinateDerivative_mul_gradient]
  unfold euclideanDivergence
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, hsum]
  ring

end

end WeightedCalderon.Profile
