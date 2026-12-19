module
public import ActualTransformedFluxIntegralQuadraticRemainder
public import ActualUniformNoncriticalLinearSegments
/-! A SINGLE noncritical state radius for the literal transformed-flux
integral factorization, and all actual spatial jets of its zero value
and zero first-state derivative. Constants precede all maps/backgrounds.
Codex AI; genuine norm, flux calculus and derivative-germ reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_uniform_transformedFlux_integral_remainder_radius
    (c K : ℝ) (hc : 0<c) (hK : 0≤K) :
    ∃ δ : ℝ,0<δ ∧ δ≤1 ∧ ∀ p γ j : ℝ,∀ J : E→L[ℝ]E,
      ‖J.adjoint‖≤K → ∀ Z : E,c≤‖J.adjoint Z‖ →
        ∀ z : E,‖z‖≤2*δ →
          (∀ t∈Icc (0:ℝ) 1,c/2≤‖J.adjoint (Z+t • z)‖) ∧
          actualTransformedFluxQuadraticRemainder p γ j J Z z=
            ∑ i : Fin n,∑ k : Fin n,(z i*z k) •
              WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
                (transformedFlux p γ j J) Z z i k := by
  obtain ⟨δ,hδ,hδ1,hAll⟩ :=
    WeightedCalderon.exists_actual_uniform_noncritical_linear_segment_radius
      («E» := E) (F := E) c K hc hK
  refine ⟨δ,hδ,hδ1,?_⟩
  intro p γ j J hJ Z hZ z hz
  have hSegment := hAll J.adjoint hJ Z hZ z hz
  refine ⟨hSegment,actual_transformedFlux_literal_integral_quadratic_remainder
    p γ j J Z z (fun t ht => ?_)⟩
  intro hzero
  have h := hSegment t ht
  rw [hzero,norm_zero] at h
  linarith

theorem actual_transformedFlux_zero_value_all_spatial_jets
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p γ j : P→ℝ) (J : P→E→L[ℝ]E) (Z : P→E) (x : P) (k : ℕ) :
    iteratedFDeriv ℝ k
      (fun y => actualTransformedFluxQuadraticRemainder (p y) (γ y) (j y) (J y) (Z y) 0) x=0 := by
  have he : (fun y => actualTransformedFluxQuadraticRemainder
      (p y) (γ y) (j y) (J y) (Z y) 0)=(fun _ : P => (0:E)) := by
    funext y
    exact actual_transformedFlux_quadratic_remainder_zero _ _ _ _ _
  simp only [he,iteratedFDeriv_fun_zero,Pi.zero_apply]

theorem actual_transformedFlux_zero_state_derivative_all_spatial_jets
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (U : Set P) (hU : IsOpen U)
    (p γ j : P→ℝ) (J : P→E→L[ℝ]E) (Z : P→E)
    (hNon : ∀ y∈U,(J y).adjoint (Z y)≠0) (x : P) (hx : x∈U) (k : ℕ) :
    iteratedFDeriv ℝ k
      (fun y => fderiv ℝ
        (actualTransformedFluxQuadraticRemainder (p y) (γ y) (j y) (J y) (Z y)) 0) x=0 := by
  have he : (fun y => fderiv ℝ
      (actualTransformedFluxQuadraticRemainder (p y) (γ y) (j y) (J y) (Z y)) 0)
      =ᶠ[𝓝 x] (fun _ : P => (0 : E→L[ℝ]E)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact actual_transformedFlux_quadratic_remainder_fderiv_zero
      (p y) (γ y) (j y) (J y) (Z y) (hNon y hy)
  have hew : (fun y => fderiv ℝ
      (actualTransformedFluxQuadraticRemainder (p y) (γ y) (j y) (J y) (Z y)) 0)
      =ᶠ[𝓝[univ] x] (fun _ : P => (0 : E→L[ℝ]E)) := by
    simpa only [nhdsWithin_univ] using he
  have hd := hew.iteratedFDerivWithin_eq (𝕜 := ℝ) he.self_of_nhds k
  simpa only [iteratedFDerivWithin_univ,iteratedFDeriv_fun_zero] using! hd

end WeightedCalderon.Profile
end
