module

public import ApproximationResidualVariation
public import CellTransport

/-!
# Actual all-order cancellation of the finite approximation

The Taylor coefficients are the integral coefficients of the actual
regularized nonlinear residual. Their update is derived from the exact
residual variation. Compact slow correctors are constructed by the proved
cell/CR solver. Source: Colbrook, Lemma 3.2 and equations (4.1), (4.6)--(4.10).
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace WeightedCalderon.Approximation

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem smoothCoefficient_add (F H : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (hH : ContDiff ℝ ∞ H) (n : ℕ) (x : E) :
    smoothCoefficient (fun z => F z + H z) n x =
      smoothCoefficient F n x + smoothCoefficient H n x := by
  unfold smoothCoefficient
  rw [iteratedDivide_add F H hF hH n]

end WeightedCalderon.Approximation

namespace WeightedCalderon.Profile

open Set

variable {ι : Type} [Fintype ι]

theorem residualCoefficient_perturbation_lt (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (n k : ℕ) (hkn : k < n + 1) (a b : ι)
    (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (hW : ContDiff ℝ ∞ W) (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (z : EuclideanSpace ℝ ι × ℝ) :
    residualCoefficient J p a b logWeight (amplitudePerturbation n ell e)
      (amplitudePerturbation n theta t) (profilePerturbation n W v) k z =
      residualCoefficient J p a b logWeight ell theta W k z := by
  let P := residualFamily J p a b logWeight ell theta W
  let K := residualPerturbationField J p n a b logWeight ell theta W e t v
  have hP : ContDiff ℝ ∞ P := residualFamily_contDiff J hJ p a b logWeight ell theta W hlog hell htheta hW
  have hK : ContDiff ℝ ∞ K := residualPerturbationField_contDiff J hJ p n a b logWeight ell theta W e t v
    hlog hell htheta hW he ht hv
  have hfun : residualFamily J p a b logWeight (amplitudePerturbation n ell e)
      (amplitudePerturbation n theta t) (profilePerturbation n W v) =
      fun q => P q + q.2 ^ (n + 1) • K q := by
    funext q
    exact (sub_eq_iff_eq_add.mp (residualFamily_perturbation_factor J hJ p n a b logWeight
      ell theta W e t v hell htheta hW he ht hv q)).trans (add_comm _ _)
  unfold residualCoefficient
  rw [hfun, Approximation.smoothCoefficient_add P (fun q => q.2 ^ (n + 1) • K q) hP
    ((contDiff_snd.pow (n + 1)).smul hK) k z,
    Approximation.smoothCoefficient_parameter_pow_smul_lt K hK k (n + 1) hkn z, add_zero]

theorem residualCoefficient_perturbation_self (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι) (hab : a ≠ b)
    (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (hW : ContDiff ℝ ∞ W) (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp)
    (hJq : ∀ s, J (euclideanWaveVector p hp a b s) = flux p 1 (euclideanWaveVector p hp a b s))
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    residualCoefficient J p a b logWeight (amplitudePerturbation n ell e)
      (amplitudePerturbation n theta t) (profilePerturbation n W v) (n + 1) (x, s) =
      residualCoefficient J p a b logWeight ell theta W (n + 1) (x, s) +
      (cellOperator p hp (fun r => v (x, r)) s +
        transportResidual p hp (fun _ => 0) (coordinateDerivative a e x) (coordinateDerivative b e x)
          (coordinateDerivative a t x) (coordinateDerivative b t x) s) := by
  let P := residualFamily J p a b logWeight ell theta W
  let K := residualPerturbationField J p n a b logWeight ell theta W e t v
  have hP : ContDiff ℝ ∞ P := residualFamily_contDiff J hJ p a b logWeight ell theta W hlog hell htheta hW
  have hK : ContDiff ℝ ∞ K := residualPerturbationField_contDiff J hJ p n a b logWeight ell theta W e t v
    hlog hell htheta hW he ht hv
  have hfun : residualFamily J p a b logWeight (amplitudePerturbation n ell e)
      (amplitudePerturbation n theta t) (profilePerturbation n W v) =
      fun q => P q + q.2 ^ (n + 1) • K q := by
    funext q
    exact (sub_eq_iff_eq_add.mp (residualFamily_perturbation_factor J hJ p n a b logWeight
      ell theta W e t v hell htheta hW he ht hv q)).trans (add_comm _ _)
  unfold residualCoefficient
  rw [hfun, Approximation.smoothCoefficient_add P (fun q => q.2 ^ (n + 1) • K q) hP
    ((contDiff_snd.pow (n + 1)).smul hK) (n + 1) (x, s),
    Approximation.smoothCoefficient_parameter_pow_smul_self K hK (n + 1) (x, s)]
  congr 1
  exact residualPerturbationField_zero J hJ p hp n a b hab logWeight ell theta W e t v
    hell htheta hW he ht hv hW0 hJq hDJq x s

end WeightedCalderon.Profile

end
