module

public import NoncriticalStateField
public import SmoothFlux

/-! Explicit smooth autonomous coefficients for the noncritical weighted
p-Laplace bootstrap. The global flux extension is constructed by the
proved cutoff regularization and agrees with the real flux and its actual
Frechet derivative on the attained noncritical band. Uniform ellipticity
is not asserted away from that band or assumed as a global flux property.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE SobolevSpace
open scoped InnerProductSpace Gradient ENNReal NNReal

variable {n : ℕ}

def regularizedFlux (p ε : ℝ) (hε : 0 < ε) : E n → E n :=
  (Approximation.exists_smooth_flux_regularization (E := E n) p ε hε).choose

theorem regularizedFlux_contDiff (p ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedFlux (n := n) p ε hε) :=
  (Approximation.exists_smooth_flux_regularization (E := E n) p ε hε).choose_spec.1

theorem regularizedFlux_eq (p ε : ℝ) (hε : 0 < ε) (a : E n) (ha : ε ≤ ‖a‖) :
    regularizedFlux p ε hε a = flux p 1 a :=
  (Approximation.exists_smooth_flux_regularization (E := E n) p ε hε).choose_spec.2.1 a ha

theorem regularizedFlux_fderiv (p ε : ℝ) (hε : 0 < ε) (a : E n) (ha : ε < ‖a‖) :
    fderiv ℝ (regularizedFlux p ε hε) a = fluxDerivative p 1 a :=
  (Approximation.exists_smooth_flux_regularization (E := E n) p ε hε).choose_spec.2.2 a ha

def regularizedCoefficient (p ε : ℝ) (hε : 0 < ε) (γ : E n → ℝ)
    (i j : Fin n) (z : StateIndex n → ℝ) : ℝ :=
  γ (statePosition z) *
    fderiv ℝ (regularizedFlux p ε hε) (stateGradient z) (EuclideanSpace.single j (1 : ℝ)) i

def regularizedForcing (p ε : ℝ) (hε : 0 < ε) (γ : E n → ℝ)
    (l : StateIndex n) (i : Fin n) (z : StateIndex n → ℝ) : ℝ :=
  match l with
  | .inl k => regularizedCoefficient p ε hε γ i k z
  | .inr (.inl _) =>
    (∑ j, regularizedCoefficient p ε hε γ i j z * stateGradient z j) -
      γ (statePosition z) * regularizedFlux p ε hε (stateGradient z) i
  | .inr (.inr k) =>
    -(∂[k] γ) (statePosition z) * regularizedFlux p ε hε (stateGradient z) i

theorem regularizedCoefficient_contDiff
    (p ε : ℝ) (hε : 0 < ε) (γ : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedCoefficient p ε hε γ i j) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun z : StateIndex n → ℝ =>
      fderiv ℝ (regularizedFlux p ε hε) (stateGradient z)) :=
    ((regularizedFlux_contDiff p ε hε).fderiv_right (by simp)).comp (stateGradient (n := n)).contDiff
  exact (hγ.comp (statePosition (n := n)).contDiff).mul
    ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp (hD.clm_apply contDiff_const))

theorem contDiff_partial_weight (γ : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (k : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (∂[k] γ) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ γ x (EuclideanSpace.single k (1 : ℝ)))
  exact (hγ.fderiv_right (by simp)).clm_apply contDiff_const

theorem regularizedForcing_contDiff
    (p ε : ℝ) (hε : 0 < ε) (γ : E n → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (l : StateIndex n) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedForcing p ε hε γ l i) := by
  cases l with
  | inl k => exact regularizedCoefficient_contDiff p ε hε γ hγ i k
  | inr l =>
    have hJ : ContDiff ℝ (⊤ : ℕ∞) (fun z : StateIndex n → ℝ =>
        regularizedFlux p ε hε (stateGradient z) i) :=
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp
        ((regularizedFlux_contDiff p ε hε).comp (stateGradient (n := n)).contDiff)
    cases l with
    | inl _ =>
      apply ContDiff.sub
      · apply ContDiff.sum
        intro j _
        exact (regularizedCoefficient_contDiff p ε hε γ hγ i j).mul
          ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).contDiff.comp (stateGradient (n := n)).contDiff)
      · exact (hγ.comp (statePosition (n := n)).contDiff).mul hJ
    | inr k =>
      exact (((contDiff_partial_weight γ hγ k).comp (statePosition (n := n)).contDiff).neg).mul hJ

theorem regularizedCoefficient_noncriticalState
    (p ε : ℝ) (hε : 0 < ε) (γ u : E n → ℝ) (x : E n)
    (hband : ε < ‖∇ u x‖) (i j : Fin n) :
    regularizedCoefficient p ε hε γ i j (noncriticalState u x) =
      fluxDerivative p (γ x) (∇ u x) (EuclideanSpace.single j (1 : ℝ)) i := by
  unfold regularizedCoefficient
  rw [statePosition_noncriticalState, stateGradient_noncriticalState,
    regularizedFlux_fderiv p ε hε (∇ u x) hband,
    fluxDerivative_weight p (γ x) (∇ u x) (EuclideanSpace.single j (1 : ℝ))]
  simp only [PiLp.smul_apply, smul_eq_mul]

end WeightedCalderon.NonlinearRegularity

end
