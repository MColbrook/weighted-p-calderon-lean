module

public import CappedWeakMaximum
public import CappedBoundaryBarrierSign
public import BoundaryBarrierPatch
public import SecondOrderBallCutoffs

/-!
# Actual localized upper boundary-size bound from genuine capped weak comparison

An actual smooth cutoff patches the lateral quadratic/exponential barrier
to the true scalar maximum outside the local window.  The lateral term
forces every positive comparison test into the core where the actual
uniform differential sign is proved.  Genuine affine trace comparison
then gives the literal linear-distance upper size bound.  All constants
are explicit geometry/datum budgets chosen before epsilon,L and the
unknown.  Their source-only uniform-center construction is separate.
Author: Codex AI.  Reuse: actual uniform barrier
calculus, genuine native weak comparison and actual ball cutoffs.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}

theorem actual_capped_local_upper_boundary_size
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f ρ b : Space (m+1) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ) (hb : ContDiff ℝ ∞ b)
    (Q : Space (m+1)) (M r c D0 F0 R G B0 d0 : ℝ)
    (hM : 1 ≤ M) (hr : 0 < r) (hc : 0 < c)
    (hD0 : 0 ≤ D0) (hF0 : 0 ≤ F0) (hR : 0 ≤ R) (hG : 0 ≤ G) (hB0 : 0 ≤ B0)
    (O : Set (Space (m+1))) (hWindow : closedBall Q (2*r) ⊆ O)
    (hInward : ∀ x ∈ O ∩ (D.carrier : Set (Space (m+1))),0 ≤ ρ x)
    (hZero : ∀ x ∈ O ∩ frontier (D.carrier : Set (Space (m+1))),ρ x=0)
    (K : ℝ≥0) (hLip : LipschitzWith K ρ) (hρQ : ρ Q=0)
    (hDatum : ∀ x ∈ closure (D.carrier : Set (Space (m+1))),|f x| ≤ M)
    (hJets : ∀ x ∈ closedBall Q r,
      ‖gradient f x‖ ≤ D0 ∧ ‖fderiv ℝ (gradient f) x‖ ≤ F0 ∧
      ‖gradient ρ x‖ ≤ R ∧ c ≤ ‖gradient ρ x‖^2 ∧
      ‖fderiv ℝ (gradient ρ) x‖ ≤ G ∧ ‖gradient b x‖ ≤ B0 ∧ ρ x ≤ d0) :
    let B := 2*M/r^2
    let Da := D0+2*B*r
    let Fa := F0+2*B*‖ContinuousLinearMap.id ℝ (Space (m+1))‖
    let k := boundaryBarrierSlope (m+1) p c G B0 R
    let A := boundaryBarrierAmplitude (m+1) p c Fa G B0 Da R d0
    let C := B*r+A*k*(K : ℝ)
    0 ≤ C ∧ ∀ (ε L : ℝ),0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),wkpBaseCoordinateCLM U x ≤ M) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        dist x Q < r → wkpBaseCoordinateCLM U x-f x ≤ C*dist x Q := by
  let B := 2*M/r^2
  let Da := D0+2*B*r
  let Fa := F0+2*B*‖ContinuousLinearMap.id ℝ (Space (m+1))‖
  let k := boundaryBarrierSlope (m+1) p c G B0 R
  let A := boundaryBarrierAmplitude (m+1) p c Fa G B0 Da R d0
  let C := B*r+A*k*(K : ℝ)
  change 0 ≤ C ∧ _
  have hB : 0 ≤ B := div_nonneg (by linarith) (sq_nonneg r)
  have hDa : 0 ≤ Da := add_nonneg hD0 (by positivity)
  have hFa : 0 ≤ Fa := add_nonneg hF0 (by positivity)
  have hk : 0 < k := boundaryBarrierSlope_pos (m+1) p c G B0 R hp hc hG hB0 hR
  have hA : 0 < A := boundaryBarrierAmplitude_pos (m+1) p c Fa G B0 Da R d0 hp hc hFa hG hB0 hDa hR
  have hBsize : 2*M ≤ B*r^2 := by
    have heq : B*r^2=2*M := by dsimp only [B];field_simp [hr.ne']
    rw [heq]
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hB hr.le) (mul_nonneg (mul_nonneg hA.le hk.le) K.coe_nonneg)
  refine ⟨hC,?_⟩
  intro ε L hε hL U H hH htrace hweak hUmax
  obtain ⟨_,_,_,_,hcut⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  obtain ⟨η,hηsupp,hηone,hηrange,_,_⟩ := hcut Q r (2*r) hr (by linarith)
  let fa := boundaryQuadraticAugmentation f B Q
  let v := boundaryBarrierFunction fa ρ A k
  let Φ := boundaryBarrierPatch η.toFun v M
  have hfa : ContDiff ℝ ∞ fa := boundaryQuadraticAugmentation_contDiff f hf B Q
  have hv : ContDiff ℝ ∞ v := by
    change ContDiff ℝ ∞ (fun x => fa x+A*(1-Real.exp (-k*ρ x)))
    fun_prop
  have hΦ : ContDiff ℝ ∞ Φ := boundaryBarrierPatch_contDiff η.toFun v M η.contDiff hv
  have hCore (x : Space (m+1)) (hx : η.toFun x ≠ 0) : x ∈ O :=
    hWindow (ball_subset_closedBall (hηsupp (subset_tsupport η.toFun hx)))
  have hPhiCore : EqOn Φ v (ball Q r) := by
    intro x hx
    change η.toFun x*v x+(1-η.toFun x)*M=v x
    rw [hηone x (ball_subset_closedBall hx)]
    ring
  have hOutside (x : Space (m+1)) (hxD : x ∈ (D.carrier : Set (Space (m+1))))
      (hx : r ≤ dist x Q) : M ≤ Φ x := by
    by_cases hηx : η.toFun x=0
    · simp only [Φ,boundaryBarrierPatch,hηx,zero_mul,sub_zero,one_mul,zero_add,le_refl]
    · apply boundaryBarrierPatch_lower_of_dominating_value η.toFun v M x (hηrange x).1
      apply actual_boundary_barrier_lateral_domination f ρ A k B r M Q x hA.le hk.le hB hr.le
      · exact (abs_le.mp (hDatum x (subset_closure hxD))).1
      · exact hInward x ⟨hCore x hηx,hxD⟩
      · exact hx
      · exact hBsize
  have hBoundary : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),f x ≤ Φ x := by
    intro x hx
    by_cases hηx : η.toFun x=0
    · have hh := (abs_le.mp (hDatum x (frontier_subset_closure hx))).2
      simpa only [Φ,boundaryBarrierPatch,hηx,zero_mul,sub_zero,one_mul,zero_add] using hh
    · have hρzero := hZero x ⟨hCore x hηx,hx⟩
      have hvf : f x ≤ v x := by
        change f x ≤ f x+B*‖x-Q‖^2+A*(1-Real.exp (-k*ρ x))
        rw [hρzero]
        simp only [mul_zero,Real.exp_zero,sub_self,mul_zero,add_zero]
        exact le_add_of_nonneg_right (mul_nonneg hB (sq_nonneg _))
      exact boundaryBarrierPatch_dominates_boundary_value η.toFun v M (f x) x
        (hηrange x).1 (hηrange x).2 hvf (abs_le.mp (hDatum x (frontier_subset_closure hx))).2
  have hSign : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      Φ x < wkpBaseCoordinateCLM U x → Profile.euclideanDivergence
        (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient Φ y)) x ≤ 0 := by
    filter_upwards [hUmax,ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hux hxD hpos
    have hx : dist x Q < r := by
      by_contra hn
      exact not_lt_of_ge (hux.trans (hOutside x hxD (le_of_not_gt hn))) hpos
    have hxBall : x ∈ ball Q r := hx
    have hxClosed : x ∈ closedBall Q r := ball_subset_closedBall hxBall
    rcases hJets x hxClosed with ⟨hDf,hFf,hDr,hcR,hGr,hDb,hVal⟩
    rw [actual_weighted_capped_divergence_congr_on_open (ball Q r) isOpen_ball Φ v b hPhiCore p ε L x hxBall]
    have hDfA : ‖gradient fa x‖ ≤ Da :=
      boundaryQuadraticAugmentation_gradient_bound f B D0 r Q x (hf.differentiable (by simp) x) hB hDf
        (by simpa only [dist_eq_norm] using hx.le)
    have hFfA : ‖fderiv ℝ (gradient fa) x‖ ≤ Fa :=
      boundaryQuadraticAugmentation_hessian_bound f B F0 Q x (hf.of_le (by simp)) hB hFf
    have hh := actual_capped_boundary_barrier_strict_supersolution p c Fa G B0 Da R d0 hp hc
      hFa hG hB0 hDa hR fa ρ b (hfa.of_le (by simp)) (hρ.of_le (by simp)) x
      (hb.differentiable (by simp) x) hVal hDfA hDr hcR hDb hFfA hGr ε L hε hL
    exact hh.le
  have hComp := actual_capped_comparison_of_classical_supersolution D p ε L hp hε hL b
    (hb.of_le (by simp)) f Φ hf.continuous.continuousOn (hΦ.of_le (by simp)) U H hH htrace hweak hBoundary hSign
  filter_upwards [hComp,ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hu hxD hx
  have hxBall : x ∈ ball Q r := hx
  rw [hPhiCore hxBall] at hu
  have hxO : x ∈ O := hWindow (closedBall_subset_closedBall (by linarith : r ≤ 2*r) (ball_subset_closedBall hxBall))
  exact (sub_le_sub_right hu (f x)).trans (actual_boundary_barrier_value_le_linear_distance f ρ A k B r Q x
    hA.le hk.le hB K hLip hρQ (hInward x ⟨hxO,hxD⟩) hx.le)

end WeightedCalderon.CriticalRegularity
