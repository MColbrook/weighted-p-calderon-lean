module
public import SobolevNoncriticalSolution
public import ClassicalNoncriticalEquation
/-! Smooth/classical upgrade for ANY retained literal C2 correction.
The genuine original weak equation and actual gradient floor remain explicit
auxiliary hypotheses, discharged by the source-only retained-T construction.
No state is reselected. Codex AI; C2/gradient proof pieces adapted from
SobolevNoncriticalSolution.lean, with the already checked noncritical bootstrap
and classical flux results reused unchanged and with their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open MeasureTheory Set SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_literal_C2_wave_smooth_of_weak_and_gradient_floor
    {n : ℕ} (Ω : TopologicalSpace.Opens (Space (n+2)))
    (p : ℝ) (hp : 1<p)
    (ell theta : Space (n+2)×ℝ→ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→Space (n+2)×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (J : ℕ) (c : Space (n+2)→ℝ) (hc : ContDiff ℝ ∞ c)
    (h : ℝ) (hh : 0<h) (hs : |h|<C.radius)
    (r : Space (n+2)→ℝ) (hr : ContDiff ℝ 2 r)
    (hWeak : ∀ phi : SmoothTest (homeomorphPreimageTestDomain
        (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) Ω),
      (∫ x,⟪actualOriginalRelativeFlux p hp ell theta c h
        (fun y => actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs y+r y) x,
        gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0)
    (hFloor : ∀ y∈Ω,waveAmplitude h 0 y/8 <
      ‖gradient (actualComposedRelativeWave p hp ell theta h
        (fun z => actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs z+r z))
        (correctedFlattenInverse n p hp ell theta C h hh.ne' hs y)‖) :
    let a := fun y => actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs y+r y
    let w := actualComposedRelativeWave p hp ell theta h a
    let V := homeomorphPreimageTestDomain
      (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) Ω
    ContDiffOn ℝ ∞ w (V : Set (Space (n+2))) ∧
      (∀ x∈V,0<‖gradient w x‖) ∧
      ∀ x∈V,(∑ i : Fin (n+2),PDE.partialDeriv i
        (fun y => Real.exp (c y)*‖gradient w y‖^(p-2)*gradient w y i) x)=0 := by
  let app := actualRelativeAmplitude n p hp ell theta C v J h hh.ne' hs
  let a := fun y => app y+r y
  let w := actualComposedRelativeWave p hp ell theta h a
  let V := homeomorphPreimageTestDomain
    (correctedFlattenHomeomorph n p hp ell theta C h hh.ne' hs) Ω
  have hTest : ∀ phi : SmoothTest V,
      (∫ x,⟪flux p (Real.exp (c x)) (gradient w x),
        gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0 := hWeak
  have happ : ContDiff ℝ ∞ app := actualRelativeAmplitude_contDiff n p hp ell theta C v hv J h hh.ne' hs
  have ha : ContDiff ℝ 2 a := (happ.of_le (by norm_num)).add hr
  have hExp : ContDiff ℝ 2 (fun y : Space (n + 2) => Real.exp (waveCoordinate 0 y / h)) :=
    ((waveCoordinate (0 : Fin (n + 2))).contDiff.div_const h).exp
  have hwC2 : ContDiff ℝ 2 w := (hExp.mul ha).comp
    ((correctedFlatten_contDiff n p hp h ell theta C.ell_smooth C.theta_smooth).of_le (by norm_num))
  have hne : ∀ x ∈ V, gradient w x ≠ 0 := by
    intro x hx
    let y := correctedFlatten n p hp h ell theta x
    have hy : y ∈ Ω := hx
    have hb := hFloor y hy
    rw [correctedFlatten_left_inverse n p hp ell theta C h hh.ne' hs x] at hb
    apply norm_pos_iff.mp
    exact (div_pos (waveAmplitude_pos h hh 0 y) (by norm_num : (0 : ℝ) < 8)).trans hb
  have hwSmooth := contDiffOn_infty_of_noncritical_gradient_tests V p hp
    (fun x => Real.exp (c x)) w hc.exp (fun x _ => Real.exp_pos _) hwC2 hne hTest
  refine ⟨hwSmooth,(fun x hx => norm_pos_iff.mpr (hne x hx)),?_⟩
  exact classical_weighted_pLaplace_eq_zero_of_smooth_noncritical V p
    (fun x => Real.exp (c x)) w hc.exp.contDiffOn hwSmooth hne hTest

end WeightedCalderon.Nonlinear
end
