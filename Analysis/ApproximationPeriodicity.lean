module

public import ApproximationFamily

/-!
# Actual fast periodicity of nonlinear residual families and coefficients

Periodicity is propagated through the actual derivatives, nonlinear flux
composition and integral remainder operators. Thus the forcing for each
recursive CR/cell step is genuinely smooth and periodic, rather than
being supplied as an assumed coefficient property.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

section VectorPeriodicity

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem deriv_periodic_vector (f : ℝ → G) (T : ℝ) (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro s
  have heq : (fun t => f (t + T)) = f := funext hf
  rw [← deriv_comp_add_const f T s, heq]

end VectorPeriodicity

variable {ι : Type} [Fintype ι]

def IsFastPeriodic {G : Type} (T : ℝ) (F : EuclideanSpace ℝ ι × ℝ → G) : Prop :=
  ∀ x, Function.Periodic (fun s => F (x, s)) T

def IsFastPeriodicFamily {G : Type} (T : ℝ) (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → G) : Prop :=
  ∀ h x, Function.Periodic (fun s => F ((x, s), h)) T

theorem slowProfileGradient_periodic (T : ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : IsFastPeriodic T W) : IsFastPeriodic T (slowProfileGradient W) := by
  intro x s
  have heq : (fun y => W (y, s + T)) = (fun y => W (y, s)) := funext (fun y => hW y s)
  change gradient (fun y => W (y, s + T)) x = gradient (fun y => W (y, s)) x
  rw [heq]

theorem normalizedApproximationGradient_periodic (h T : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : IsFastPeriodic T W) : IsFastPeriodic T (normalizedApproximationGradient h a b ell theta W) := by
  intro x s
  have hfast := deriv_periodic_vector (fun r => W (x, r)) T (hW x)
  have hvalue : W (x, s + T) = W (x, s) := by convert! hW x s using 1
  have hfastval : deriv (fun r => W (x, r)) (s + T) = deriv (fun r => W (x, r)) s := by
    convert! hfast s using 1
  have hgrad : slowProfileGradient W (x, s + T) = slowProfileGradient W (x, s) := by
    convert! slowProfileGradient_periodic T W hW x s using 1
  dsimp only [normalizedApproximationGradient, fastProfileDerivative]
  rw [hvalue, hfastval, hgrad]

theorem fluxFieldResidual_periodic (p h T : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (hF : IsFastPeriodic T F) :
    IsFastPeriodic T (fluxFieldResidual p h a b logWeight ell theta F) := by
  intro x s
  have hfast := deriv_periodic_vector (fun r => F (x, r)) T (hF x)
  have hvalue : F (x, s + T) = F (x, s) := by convert! hF x s using 1
  have hfastval : deriv (fun r => F (x, r)) (s + T) = deriv (fun r => F (x, r)) s := by
    convert! hfast s using 1
  have heq : (fun y => F (y, s + T)) = (fun y => F (y, s)) := funext (fun y => hF y s)
  dsimp only [fluxFieldResidual, fastVectorDerivative]
  rw [hvalue, hfastval, heq]

theorem independentNonlinearOperator_periodic
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p h T : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hW : IsFastPeriodic T W) :
    IsFastPeriodic T (independentNonlinearOperator J p h a b logWeight ell theta W) := by
  have hG := normalizedApproximationGradient_periodic h T a b ell theta W hW
  exact fluxFieldResidual_periodic p h T a b logWeight ell theta _
    (fun x s => congrArg J (hG x s))

theorem residualFamily_periodic
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p T : ℝ) (a b : ι)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (hW : IsFastPeriodicFamily T W) :
    IsFastPeriodicFamily T (residualFamily J p a b logWeight ell theta W) := by
  intro h
  exact independentNonlinearOperator_periodic J p h T a b logWeight
    (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) (profileFamilyAt W h) (hW h)

section Coefficients

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smoothDivide_fastPeriodic (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → G)
    (hF : ContDiff ℝ ∞ F) (T : ℝ) (hFp : IsFastPeriodicFamily T F) :
    IsFastPeriodicFamily T (Approximation.smoothDivide F) := by
  intro h x s
  have heq : (fun r => F ((x, s + T), r)) = (fun r => F ((x, s), r)) :=
    funext (fun r => hFp r x s)
  unfold Approximation.smoothDivide
  apply intervalIntegral.integral_congr
  intro t _
  unfold Approximation.partialParameter
  change fderiv ℝ F ((x, s + T), t * h) (0, 1) = fderiv ℝ F ((x, s), t * h) (0, 1)
  rw [← (hasDerivAt_fastSlice F (x, s + T) (t * h)
      (hF.differentiable (by simp) _)).deriv,
    ← (hasDerivAt_fastSlice F (x, s) (t * h)
      (hF.differentiable (by simp) _)).deriv, heq]

theorem iteratedDivide_fastPeriodic [CompleteSpace G]
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hFp : IsFastPeriodicFamily T F) (k : ℕ) :
    IsFastPeriodicFamily T (Approximation.iteratedDivide F k) := by
  induction k with
  | zero => exact hFp
  | succ k ih =>
    exact smoothDivide_fastPeriodic _ (Approximation.iteratedDivide_contDiff F hF k) T ih

theorem smoothCoefficient_fastPeriodic [CompleteSpace G]
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (T : ℝ) (hFp : IsFastPeriodicFamily T F) (k : ℕ) :
    IsFastPeriodic T (Approximation.smoothCoefficient F k) :=
  iteratedDivide_fastPeriodic F hF T hFp k 0

end Coefficients

theorem residualCoefficient_periodic (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p T : ℝ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) (hWp : IsFastPeriodicFamily T W) (k : ℕ) :
    IsFastPeriodic T (residualCoefficient J p a b logWeight ell theta W k) :=
  smoothCoefficient_fastPeriodic _
    (residualFamily_contDiff J hJ p a b logWeight ell theta W hlog hell htheta hW) T
    (residualFamily_periodic J p T a b logWeight ell theta W hWp) k

end

end WeightedCalderon.Profile
