module
public import ActualPartialAngularFourierAlgebra
/-! Literal all-transverse second derivative symbol for the ACTUAL partial
Fourier transform. This includes the zero-frequency and zero-transverse-
dimension cases and retains the full Euclidean norm. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap LineDeriv ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type} [Fintype ι]
local notation "T" => EuclideanSpace ℝ ι

def actualJointDirectionalDerivative (v : P × T) (f : P × T → ℂ) : P × T → ℂ :=
  fun q => fderiv ℝ f q v

theorem actualJointDirectionalDerivative_contDiff (v : P × T)
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (actualJointDirectionalDerivative v f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem actualJointDirectionalDerivative_hasCompactSupport (v : P × T)
    (f : P × T → ℂ) (hc : HasCompactSupport f) :
    HasCompactSupport (actualJointDirectionalDerivative v f) :=
  hc.fderiv_apply ℝ v

def actualTransverseLaplacian (f : P × T → ℂ) : P × T → ℂ :=
  fun q => ∑ j : ι, actualJointDirectionalDerivative
    (0,EuclideanSpace.basisFun ι ℝ j)
      (actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ j) f) q

theorem actualTransverseLaplacian_contDiff
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (actualTransverseLaplacian f) := by
  apply ContDiff.sum
  intro j _
  exact actualJointDirectionalDerivative_contDiff _ _
    (actualJointDirectionalDerivative_contDiff _ f hf)

theorem actualTransverseLaplacian_hasCompactSupport
    (f : P × T → ℂ) (hc : HasCompactSupport f) :
    HasCompactSupport (actualTransverseLaplacian f) := by
  let F : ι → P × T → ℂ := fun j =>
    actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ j)
      (actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ j) f)
  have hh : HasCompactSupport (∑ j : ι, F j) :=
    HasCompactSupport.finset_sum fun j _ =>
      actualJointDirectionalDerivative_hasCompactSupport
        (0,EuclideanSpace.basisFun ι ℝ j) _
        (actualJointDirectionalDerivative_hasCompactSupport
          (0,EuclideanSpace.basisFun ι ℝ j) f hc)
  convert hh using 1
  funext q
  simp only [actualTransverseLaplacian,Finset.sum_apply,F]

theorem actualPartialAngularFourier_transverse_laplacian
    (f : P × T → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (p : P) (ξ : T) :
    actualPartialAngularFourier (actualTransverseLaplacian f) p ξ =
      (-Complex.ofReal (‖ξ‖^2))*actualPartialAngularFourier f p ξ := by
  classical
  let F : ι → P × T → ℂ := fun j =>
    actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ j)
      (actualJointDirectionalDerivative (0,EuclideanSpace.basisFun ι ℝ j) f)
  have hF : ∀ j ∈ Finset.univ, ContDiff ℝ ∞ (F j) := fun j _ =>
    actualJointDirectionalDerivative_contDiff _ _
      (actualJointDirectionalDerivative_contDiff _ f hf)
  have hcF : ∀ j ∈ Finset.univ, HasCompactSupport (F j) := fun j _ =>
    actualJointDirectionalDerivative_hasCompactSupport _ _
      (actualJointDirectionalDerivative_hasCompactSupport _ f hc)
  change actualPartialAngularFourier (fun q => ∑ j : ι, F j q) p ξ = _
  rw [actualPartialAngularFourier_sum Finset.univ F hF hcF]
  calc
    _ = ∑ j : ι, (-Complex.ofReal ((ξ j)^2))*actualPartialAngularFourier f p ξ := by
      apply Finset.sum_congr rfl
      intro j _
      have h := actualPartialAngularFourier_transverse_second f hf hc p
        (EuclideanSpace.basisFun ι ℝ j) (EuclideanSpace.basisFun ι ℝ j) ξ
      have hFun : F j = (fun q => fderiv ℝ
          (fun r => fderiv ℝ f r (0,EuclideanSpace.basisFun ι ℝ j)) q
            (0,EuclideanSpace.basisFun ι ℝ j)) := by
        funext q
        rfl
      rw [hFun]
      simpa only [EuclideanSpace.inner_basisFun_real,pow_two] using h
    _ = _ := by
      have hnorm : (∑ j : ι, Complex.ofReal ((ξ j)^2)) =
          Complex.ofReal (‖ξ‖^2) := by
        exact_mod_cast (EuclideanSpace.real_norm_sq_eq ξ).symm
      rw [←Finset.sum_mul,Finset.sum_neg_distrib,hnorm]

end WeightedCalderon.TransverseFourier
end
