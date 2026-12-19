module
public import ActualSobolevFluxPointwise
public import LocalSemiclassicalHilbert
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction
/-! D139 locality and genuine restriction of ALL scalar weak rows. Codex AI.
Open-positive Lebesgue uniqueness and total Frechet derivative locality ensure
that the SAME original smooth reading, not an unrelated extension, is retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.Friedrichs WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_remainderFlux_eq_of_eventuallyEq
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n+2)×ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n+2)×ℝ → ℝ) (M : ℕ) (c : Space (n+2) → ℝ)
    (h : ℝ) (hh : h≠0) (hs : |h| < C.radius)
    (u w : Space (n+2) → ℝ) (y : Space (n+2)) (he : u=ᶠ[𝓝 y]w) :
    actualNonlinearRemainderFluxField p hp ell theta C v M c h hh hs u y =
      actualNonlinearRemainderFluxField p hp ell theta C v M c h hh hs w y := by
  have hRel (a b : Space (n+2) → ℝ) (hab : a=ᶠ[𝓝 y]b) :
      relativeGradient 0 h a y=relativeGradient 0 h b y := by
    simp only [relativeGradient,gradient,Function.comp_apply,hab.self_of_nhds,
      hab.fderiv_eq]
  let app := actualRelativeAmplitude n p hp ell theta C v M h hh hs
  have hApp : (fun z => app z+u z)=ᶠ[𝓝 y](fun z => app z+w z) := by
    filter_upwards [he] with z hz
    rw [hz]
  dsimp only [actualNonlinearRemainderFluxField,actualTransformedRelativeFlux,
    actualC1LinearizedFluxField,transformedLinearFluxField]
  rw [hRel _ _ hApp,hRel _ _ he]

theorem actual_remainderFlux_eqOn_of_ae_eq
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n+2)×ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n+2)×ℝ → ℝ) (M : ℕ) (c : Space (n+2) → ℝ)
    (h : ℝ) (hh : h≠0) (hs : |h| < C.radius)
    (Ω : Set (Space (n+2))) (hΩ : IsOpen Ω)
    (u w : Space (n+2) → ℝ) (hu : ContinuousOn u Ω) (hw : ContinuousOn w Ω)
    (he : u=ᵐ[volume.restrict Ω]w) :
    EqOn (actualNonlinearRemainderFluxField p hp ell theta C v M c h hh hs u)
      (actualNonlinearRemainderFluxField p hp ell theta C v M c h hh hs w) Ω := by
  have hEq := Measure.eqOn_open_of_ae_eq he hΩ hu hw
  intro y hy
  apply actual_remainderFlux_eq_of_eventuallyEq
  filter_upwards [hΩ.mem_nhds hy] with z hz
  exact hEq hz

theorem actual_scaled_Hilbert_restriction_le
    {n k : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (h : ℝ) (hh : 0 ≤ h) (U : WkpSpaceOn n k 2 univ) :
    localScaledHilbertNorm h
      (restrictCLM hΩ.measurableSet (subset_univ Ω) U) ≤ scaledHilbertNorm h U := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro d _hd
  change (h^d.toList.length*
    ‖restrictDerivLp (subset_univ Ω) (wkpCoordinateCLM d U)‖)^2 ≤
      (h^d.toList.length*‖wkpCoordinateCLM d U‖)^2
  gcongr
  exact norm_restrictDerivLp_le (subset_univ Ω) _

theorem actual_scaled_vector_Hilbert_restriction_le
    {n k d : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (h : ℝ) (hh : 0 ≤ h) (U : Fin d → WkpSpaceOn n k 2 univ) :
    Real.sqrt (∑ i : Fin d,
      (localScaledHilbertNorm h
        (restrictCLM hΩ.measurableSet (subset_univ Ω) (U i)))^2) ≤
      Real.sqrt (∑ i : Fin d,(scaledHilbertNorm h (U i))^2) := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _hi
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (actual_scaled_Hilbert_restriction_le hΩ h hh (U i)) 2

end WeightedCalderon.Nonlinear
end
