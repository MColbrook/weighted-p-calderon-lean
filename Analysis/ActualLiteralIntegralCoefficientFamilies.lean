module
public import ActualUniformSmoothPeriodicFluxPrimitives
public import ActualUniformParametricFluxAnnulus
public import ActualRegularizedFluxCoefficientIdentification
/-! Source-only globally smooth periodic models of the LITERAL integral
Taylor coefficients of the original transformed flux. The same parameter
and state radii precede every finite derivative order. Codex AI;
the actual inverse, background and annular germ constructions are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => Space (n+2)
local notation "P" => (E×ℝ)×ℝ

theorem exists_actual_literal_integral_coefficient_families
    (p : ℝ) (hp : 1<p) (ell theta : E×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→E×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : E→ℝ) (hc : ContDiff ℝ ∞ c) (K : Set E) (hK : IsCompact K) :
    ∃ (F : Fin (n+2)→Fin (n+2)→P×E→E) (epsilon delta : ℝ),
      0<epsilon ∧ epsilon<C.radius ∧ epsilon≤1 ∧ 0<delta ∧ delta≤1 ∧
      (∀ i j,ContDiff ℝ ∞ (F i j)) ∧
      (∀ i j h y z s,
        F i j (((y,s+flattenFastPeriod p),h),z)=F i j (((y,s),h),z)) ∧
      ∀ h : ℝ,∀ hh : 0<h,h≤epsilon → ∀ hs : |h|<C.radius,
        ∀ y∈K,∀ z : E,‖z‖≤2*delta → ∀ i j : Fin (n+2),
          let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hs y
          let L := fderiv ℝ (correctedFlatten n p hp h ell theta) X
          let Z := relativeGradient 0 h
            (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs) y
          F i j (((y,y 1/h),h),z)=
            WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
              (transformedFlux p (Real.exp (c X)) L.det L) Z z i j := by
  obtain ⟨W,J,Q,epsilon,B,hW,hJ,hQ,hWp,hJp,hQp,
      he,heR,he1,hB,hBounds,hValue⟩ :=
    exists_actual_uniform_smooth_periodic_flux_primitives
      p hp ell theta C v hv hvp M c hc K hK
  let A : Set P := {q | |q.2|≤epsilon ∧ q.1.1∈K}
  obtain ⟨g,delta,hg,hd,hd1,hAnnulus⟩ :=
    exists_actual_uniform_parametric_flux_annulus
      p (1/4) B (by norm_num) (zero_le_one.trans hB) A J Q
      (fun q hq => (hBounds q.2 hq.1 q.1.1 hq.2 q.1.2).2.1)
      (fun q hq => ⟨(hBounds q.2 hq.1 q.1.1 hq.2 q.1.2).2.2.2,
        (hBounds q.2 hq.1 q.1.1 hq.2 q.1.2).2.2.1⟩)
  let F : Fin (n+2)→Fin (n+2)→P×E→E := fun i j q =>
    WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
      (actualRegularizedParametricFlux g W J Q q.1) 0 q.2 i j
  refine ⟨F,epsilon,delta,he,heR,he1,hd,hd1,?_,?_,?_⟩
  · intro i j
    exact actualRegularizedParametricFlux_integral_coefficient_contDiff
      g hg W hW J hJ Q hQ i j
  · intro i j h y z s
    exact actualRegularizedParametricFlux_integral_coefficient_eq_of_primitive_values
      g W J Q (((y,s+flattenFastPeriod p),h)) (((y,s),h))
      (hWp h y s) (hJp h y s) (hQp h y s) z i j
  · intro h hh hhe hs y hy z hz i j
    let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hs y
    let L := fderiv ℝ (correctedFlatten n p hp h ell theta) X
    let Z := relativeGradient 0 h
      (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs) y
    let q : P := ((y,y 1/h),h)
    have hq : q∈A := ⟨by change |h|≤epsilon; simpa only [abs_of_pos hh] using hhe,hy⟩
    have hVal := hValue h hh hhe hs y hy
    have hWr : W q=Real.exp (c X)/L.det := hVal.1
    have hJr : J q=L := hVal.2.1
    have hQr : Q q=L.adjoint Z := hVal.2.2
    apply actualRegularizedParametricFlux_integral_coefficient_eq_literal
      g W J Q q p (Real.exp (c X)) L.det L Z z i j hWr hJr hQr
    intro t ht
    have hGerm := (hAnnulus q hq z hz t ht).2.2
    have hArg : Q q+(J q).adjoint (t • z)=L.adjoint (Z+t • z) := by
      rw [hJr,hQr,map_add]
    simpa only [hArg] using hGerm

end WeightedCalderon.Profile
end
