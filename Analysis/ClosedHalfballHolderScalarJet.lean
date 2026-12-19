module
public import ClosedHalfspaceScalarJet
public import ClosedHalfspaceScalarTraceContinuity

/-! Actual open scalar derivatives with a Holder modulus and genuine Dirichlet
limits construct a scalar, a continuous Holder jet, and its TRUE relative
derivative on a smaller closed half-ball. The scalar is constructed from the
actual trace limits; Mathlib's dense uniform extension constructs the jet;
the convex-open scalar derivative-limit theorem identifies that jet as the
actual scalar derivative. No desired closed jet is assumed.
Codex AI; cited Mathlib proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_closed_halfball_holder_scalar_jet
    {m : ℕ} (vc f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : Continuous f) (P : EuclideanSpace ℝ (Fin (m+1))) (r : ℝ) (hr : 0 < r)
    (C a : ℝ≥0) (ha : 0 < a)
    (hDiff : DifferentiableOn ℝ vc (ball P r ∩ HalfSpace.upper (m+1)))
    (hHolder : HolderOnWith C a (fderiv ℝ vc) (ball P r ∩ HalfSpace.upper (m+1)))
    (hTrace : ∀ x ∈ ball P r,x (Fin.last m) = 0 →
      Tendsto vc (nhdsWithin x (HalfSpace.upper (m+1))) (nhds (f x))) :
    ∃ (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      (J : EuclideanSpace ℝ (Fin (m+1)) →
        EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ),
      EqOn u vc (ball P (r/2) ∩ HalfSpace.upper (m+1)) ∧
      EqOn u f (ball P (r/2) ∩ {x | x (Fin.last m) = 0}) ∧
      ContinuousOn u (ball P (r/2) ∩ {x | 0 ≤ x (Fin.last m)}) ∧
      ContinuousOn J (ball P (r/2) ∩ {x | 0 ≤ x (Fin.last m)}) ∧
      HolderOnWith C a J (ball P (r/2) ∩ {x | 0 ≤ x (Fin.last m)}) ∧
      EqOn J (fderiv ℝ vc) (ball P (r/2) ∩ HalfSpace.upper (m+1)) ∧
      ∀ x ∈ ball P (r/2) ∩ {x | 0 ≤ x (Fin.last m)},
        HasFDerivWithinAt u (J x) {y | 0 ≤ y (Fin.last m)} x := by
  classical
  let T := ball P r ∩ HalfSpace.upper (m+1)
  have hT : IsOpen T := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hvcCont : ContinuousOn vc T := hDiff.continuousOn
  obtain ⟨u,huVC,huF,huCont⟩ :=
    exists_actual_continuous_closed_halfspace_scalar_from_trace_limits vc f hf P r
      hvcCont hTrace
  obtain ⟨J,hJCont,hJEq,hJHolder⟩ :=
    exists_actual_holder_extension_to_closure (fderiv ℝ vc) T C a ha hHolder
  have hInner : ball P (r/2) ⊆ ball P r := by
    apply ball_subset_ball
    linarith only [hr]
  have hInnerClosure : ball P (r/2) ∩ {x | 0 ≤ x (Fin.last m)} ⊆ closure T := by
    intro x hx
    exact actual_open_ball_closed_upper_subset_halfball_closure P r
      ⟨hInner hx.1,hx.2⟩
  have hInnerBig : ball P (r/2) ∩ {x | 0 ≤ x (Fin.last m)} ⊆
      ball P r ∩ {x | 0 ≤ x (Fin.last m)} := by
    intro x hx
    exact ⟨hInner hx.1,hx.2⟩
  have hInnerOpen : ball P (r/2) ∩ HalfSpace.upper (m+1) ⊆ T := by
    intro x hx
    exact ⟨hInner hx.1,hx.2⟩
  have hGerm (x : EuclideanSpace ℝ (Fin (m+1)))
      (hx : x ∈ ball P (r/2) ∩ HalfSpace.upper (m+1)) : u =ᶠ[nhds x] vc := by
    filter_upwards [hT.mem_nhds (hInnerOpen hx)] with y hy
    exact huVC hy
  have huDiff : DifferentiableOn ℝ u (ball P (r/2) ∩ HalfSpace.upper (m+1)) := by
    intro x hx
    have hVCAt : DifferentiableAt ℝ vc x :=
      (hDiff x (hInnerOpen hx)).differentiableAt (hT.mem_nhds (hInnerOpen hx))
    exact (hVCAt.congr_of_eventuallyEq (hGerm x hx)).differentiableWithinAt
  have huJ : ∀ x ∈ ball P (r/2) ∩ HalfSpace.upper (m+1),fderiv ℝ u x = J x := by
    intro x hx
    have hD : fderiv ℝ u x = fderiv ℝ vc x :=
      ((hGerm x hx).fderiv (𝕜 := ℝ)).self_of_nhds
    exact hD.trans (hJEq (hInnerOpen hx)).symm
  refine ⟨u,J,huVC.mono hInnerOpen,?_,huCont.mono hInnerBig,
    hJCont.mono hInnerClosure,hJHolder.mono hInnerClosure,hJEq.mono hInnerOpen,?_⟩
  · intro x hx
    exact huF ⟨hInner hx.1,hx.2⟩
  · exact actual_closed_halfspace_derivative_of_continuous_interior_jet u J P (r/2)
      huDiff (huCont.mono hInnerBig) (hJCont.mono hInnerClosure) huJ

end WeightedCalderon.CriticalRegularity
