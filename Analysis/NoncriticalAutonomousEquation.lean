module

public import NoncriticalAutonomousModel

/-! The constructed autonomous system is derived from the actual C2
weighted p-Laplace equation. Coordinate and value equations are algebraic;
the gradient equations follow from actual distributional differentiation
and symmetry of true second derivatives. No system equation, PDE bridge,
or higher regularity conclusion is an assumed field.
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE SobolevSpace
open PDE.Elliptic.Regularity.Quasilinear.Bootstrap
open scoped InnerProductSpace Gradient ENNReal NNReal

variable {n : ℕ}

theorem clm_apply_eq_matrix_sum (L : E n →L[ℝ] E n) (v : E n) (i : Fin n) :
    L v i = ∑ j, L (EuclideanSpace.single j (1 : ℝ)) i * v j := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hL : L v = ∑ j : Fin n, v j • L (EuclideanSpace.single j (1 : ℝ)) := by
    simpa only [map_sum, map_smul] using congrArg L hv
  simpa [mul_comm] using congrArg (fun w : E n => w i) hL

theorem partialDeriv_gradient_component
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (u : E n → ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (x : E n) (hx : x ∈ Ω) (j k : Fin n) :
    (∂[k] (fun y => ∇ u y j)) x = (∂[k] (∇ u)) x j := by
  have hg := gradient_contDiffOn_one_of_contDiffOn_two Ω hΩ u hu
  simpa [Function.comp_def, EuclideanSpace.proj] using
    (EuclideanSpace.proj j : E n →L[ℝ] ℝ).partialDeriv_comp k
      ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))

theorem regularized_state_position_flux
    (p ε : ℝ) (hε : 0 < ε) (γ u : E n → ℝ) (x : E n) (i k : Fin n) :
    (∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) *
      (∂[j] (fun y => noncriticalState u y (.inl k))) x) -
        regularizedForcing p ε hε γ (.inl k) i (noncriticalState u x) = 0 := by
  simp [regularizedForcing, noncriticalState, partialDeriv_coord, mul_ite]

theorem regularized_state_value_flux
    (p ε : ℝ) (hε : 0 < ε) (γ u : E n → ℝ) (x : E n)
    (hband : ε < ‖∇ u x‖) (i : Fin n) :
    (∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) *
      (∂[j] (fun y => noncriticalState u y (.inr (.inl ())))) x) -
        regularizedForcing p ε hε γ (.inr (.inl ())) i (noncriticalState u x) =
          flux p (γ x) (∇ u x) i := by
  change (∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) * (∂[j] u) x) -
      ((∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) * stateGradient (noncriticalState u x) j) -
        γ (statePosition (noncriticalState u x)) * regularizedFlux p ε hε (stateGradient (noncriticalState u x)) i) = _
  rw [statePosition_noncriticalState, stateGradient_noncriticalState,
    regularizedFlux_eq p ε hε (∇ u x) hband.le]
  simp only [gradient_apply_eq_partialDeriv]
  rw [← weightedFluxCoordinates_eq_flux p γ (∇ u) i x]
  unfold weightedFluxCoordinates
  ring

theorem regularized_state_gradient_flux
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p ε : ℝ) (hε : 0 < ε) (γ u : E n → ℝ)
    (hu : ContDiffOn ℝ 2 u Ω) (x : E n) (hx : x ∈ Ω)
    (hband : ε < ‖∇ u x‖) (i k : Fin n) :
    (∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) *
      (∂[j] (fun y => noncriticalState u y (.inr (.inr k)))) x) -
        regularizedForcing p ε hε γ (.inr (.inr k)) i (noncriticalState u x) =
      (∂[k] γ) x * flux p 1 (∇ u x) i +
        fluxDerivative p (γ x) (∇ u x) ((∂[k] (∇ u)) x) i := by
  have hrow (j : Fin n) :
      (∂[j] (fun y => noncriticalState u y (.inr (.inr k)))) x =
        (∂[k] (∇ u)) x j := by
    have hs := gradient_partialDeriv_symmetric Ω hΩ u hu x hx k j
    have hp := partialDeriv_gradient_component Ω hΩ u hu x hx j k
    simpa [noncriticalState, gradient_apply_eq_partialDeriv] using hs.trans hp
  have hsum : (∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) *
      (∂[j] (fun y => noncriticalState u y (.inr (.inr k)))) x) =
        fluxDerivative p (γ x) (∇ u x) ((∂[k] (∇ u)) x) i := by
    simp_rw [hrow, regularizedCoefficient_noncriticalState p ε hε γ u x hband]
    exact (clm_apply_eq_matrix_sum (fluxDerivative p (γ x) (∇ u x)) ((∂[k] (∇ u)) x) i).symm
  rw [hsum]
  simp only [regularizedForcing, statePosition_noncriticalState, stateGradient_noncriticalState,
    regularizedFlux_eq p ε hε (∇ u x) hband.le]
  ring

theorem hasZeroWeakDivergenceOn_regularizedState_system
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (p ε : ℝ) (hε : 0 < ε) (γ u : E n → ℝ)
    (hγ : ContDiffOn ℝ 1 γ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hband : ∀ x ∈ Ω, ε < ‖∇ u x‖)
    (heq : HasZeroWeakDivergenceOn Ω (fun i x => flux p (γ x) (∇ u x) i)) :
    ∀ l : StateIndex n, HasZeroWeakDivergenceOn Ω (fun i x =>
      (∑ j, regularizedCoefficient p ε hε γ i j (noncriticalState u x) *
        (∂[j] (fun y => noncriticalState u y l)) x) -
          regularizedForcing p ε hε γ l i (noncriticalState u x)) := by
  intro l
  cases l with
  | inl k =>
    have hz : HasZeroWeakDivergenceOn Ω (fun _ _ => (0 : ℝ)) := by
      intro φ
      simp
    exact hz.congr hΩ (fun i x _ => (regularized_state_position_flux p ε hε γ u x i k).symm)
  | inr l =>
    cases l with
    | inl j =>
      cases j
      exact heq.congr hΩ (fun i x hx => (regularized_state_value_flux p ε hε γ u x (hband x hx) i).symm)
    | inr k =>
      have hg := gradient_contDiffOn_one_of_contDiffOn_two Ω hΩ u hu
      have hne : ∀ x ∈ Ω, ∇ u x ≠ 0 := by
        intro x hx
        exact norm_ne_zero_iff.mp (ne_of_gt (hε.trans (hband x hx)))
      have hd := hasZeroWeakDivergenceOn_differentiated_weightedFlux Ω hΩ p γ (∇ u) hγ hg hne heq k
      exact hd.congr hΩ (fun i x hx => (regularized_state_gradient_flux Ω hΩ p ε hε γ u hu x hx (hband x hx) i k).symm)

end WeightedCalderon.NonlinearRegularity

end
