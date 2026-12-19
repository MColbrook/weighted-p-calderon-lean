module

public import BoundarySizeGeometry
public import CappedLocalBoundarySize
public import CommonAEBoundaryCenter

/-!
# Actual source-derived regularization-uniform common-center boundary size

Actual source geometry constructs one radius and all derivative budgets.
The literal upper/lower capped barriers and genuine weak comparison give
both signs with the SAME outside constant before all positive caps.  The
actual scalar maximum follows from the real affine Dirichlet trace.  A
true countable dense synchronization produces ONE AE spatial set carrying
EVERY nearby boundary center estimate, so a later point-dependent boundary
projection is legitimate.  No geometry, value/gradient bound, comparison
or admissible-test certificate is supplied to the source endpoint.
Author: Codex AI.  Reuse: actual defining geometry,
weak maximum/comparison, uniform capped barriers and common-AE topology.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

 def boundarySizeGeometryConstant {n : ℕ} {D : SmoothBoundedDomain n} {f b : Space n → ℝ} {P : Space n}
    (p : ℝ) (g : BoundarySizeGeometry D f b P) : ℝ :=
  let B := 2*g.scalarMaximum/g.radius^2
  let Da := g.datumGradBudget+2*B*g.radius
  let Fa := g.datumHessBudget+2*B*‖ContinuousLinearMap.id ℝ (Space n)‖
  let k := boundaryBarrierSlope n p g.floor g.hessBudget g.weightBudget g.gradBudget
  let A := boundaryBarrierAmplitude n p g.floor Fa g.hessBudget g.weightBudget Da g.gradBudget g.valueBudget
  B*g.radius+A*k*(g.lip : ℝ)

 theorem actual_capped_two_sided_boundary_size_from_geometry {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f b : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (P : Space (m+1)) (g : BoundarySizeGeometry D f b P)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (hH : (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    (htrace : U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))))
    (hweak : ∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0)
    (Q : Space (m+1)) (hQ : Q ∈ frontier (D.carrier : Set (Space (m+1))) ∩ ball P g.radius) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      dist x Q < g.radius → |wkpBaseCoordinateCLM U x-f x| ≤ boundarySizeGeometryConstant p g*dist x Q := by
  obtain ⟨hρQ,hWindow,hJets⟩ := g.centers Q hQ
  have hJetsPlus : ∀ x ∈ closedBall Q g.radius,
      ‖gradient f x‖ ≤ g.datumGradBudget ∧ ‖fderiv ℝ (gradient f) x‖ ≤ g.datumHessBudget ∧
      ‖gradient g.rho x‖ ≤ g.gradBudget ∧ g.floor ≤ ‖gradient g.rho x‖^2 ∧
      ‖fderiv ℝ (gradient g.rho) x‖ ≤ g.hessBudget ∧ ‖gradient b x‖ ≤ g.weightBudget ∧ g.rho x ≤ g.valueBudget := by
    intro x hx
    rcases hJets x hx with ⟨hDf,hFf,_,_,hDr,hFloor,hGr,hDb,hVal⟩
    exact ⟨hDf,hFf,hDr,hFloor,hGr,hDb,hVal⟩
  have hJetsMinus : ∀ x ∈ closedBall Q g.radius,
      ‖gradient (fun y => -f y) x‖ ≤ g.datumGradBudget ∧
      ‖fderiv ℝ (gradient (fun y => -f y)) x‖ ≤ g.datumHessBudget ∧
      ‖gradient g.rho x‖ ≤ g.gradBudget ∧ g.floor ≤ ‖gradient g.rho x‖^2 ∧
      ‖fderiv ℝ (gradient g.rho) x‖ ≤ g.hessBudget ∧ ‖gradient b x‖ ≤ g.weightBudget ∧ g.rho x ≤ g.valueBudget := by
    intro x hx
    rcases hJets x hx with ⟨_,_,hDf,hFf,hDr,hFloor,hGr,hDb,hVal⟩
    exact ⟨hDf,hFf,hDr,hFloor,hGr,hDb,hVal⟩
  have hUmax := actual_capped_weak_upper_bound D p ε L hp hε hL b (hb.of_le (by simp))
    f hf.continuous.continuousOn g.scalarMaximum
    (fun x hx => (le_abs_self _).trans (g.datum_bound x (frontier_subset_closure hx))) U H hH htrace hweak
  have hPlus := (actual_capped_local_upper_boundary_size D p hp f g.rho b hf g.rho_smooth hb Q
    g.scalarMaximum g.radius g.floor g.datumGradBudget g.datumHessBudget g.gradBudget g.hessBudget g.weightBudget g.valueBudget
    g.scalarMaximum_one_le g.radius_pos g.floor_pos g.datumGradBudget_nonneg g.datumHessBudget_nonneg
    g.gradBudget_nonneg g.hessBudget_nonneg g.weightBudget_nonneg g.window hWindow g.inward g.zero_boundary
    g.lip g.rho_lipschitz hρQ g.datum_bound hJetsPlus).2 ε L hε hL U H hH htrace hweak hUmax
  have hHneg : (wkpBaseCoordinateCLM (-H) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => -f x := by
    rw [map_neg]
    exact (Lp.coeFn_neg _).trans (hH.fun_comp Neg.neg)
  have htraceN : -U-(-H) ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))) := by
    rw [show -U-(-H)=-(U-H) by abel]
    exact (wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space (m+1))))).neg_mem htrace
  have hweakN := actual_capped_native_neg_weak p ε L b U hweak
  have hDatumN : ∀ x ∈ closure (D.carrier : Set (Space (m+1))),|(-f x)| ≤ g.scalarMaximum := by
    intro x hx
    rw [abs_neg]
    exact g.datum_bound x hx
  have hUNmax := actual_capped_weak_upper_bound D p ε L hp hε hL b (hb.of_le (by simp))
    (fun x => -f x) hf.neg.continuous.continuousOn g.scalarMaximum
    (fun x hx => (neg_le_abs _).trans (g.datum_bound x (frontier_subset_closure hx))) (-U) (-H) hHneg htraceN hweakN
  have hMinus := (actual_capped_local_upper_boundary_size D p hp (fun x => -f x) g.rho b hf.neg g.rho_smooth hb Q
    g.scalarMaximum g.radius g.floor g.datumGradBudget g.datumHessBudget g.gradBudget g.hessBudget g.weightBudget g.valueBudget
    g.scalarMaximum_one_le g.radius_pos g.floor_pos g.datumGradBudget_nonneg g.datumHessBudget_nonneg
    g.gradBudget_nonneg g.hessBudget_nonneg g.weightBudget_nonneg g.window hWindow g.inward g.zero_boundary
    g.lip g.rho_lipschitz hρQ hDatumN hJetsMinus).2 ε L hε hL (-U) (-H) hHneg htraceN hweakN hUNmax
  have hBaseN : (wkpBaseCoordinateCLM (-U) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => -wkpBaseCoordinateCLM U x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  change ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
    dist x Q < g.radius → wkpBaseCoordinateCLM U x-f x ≤ boundarySizeGeometryConstant p g*dist x Q at hPlus
  change ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
    dist x Q < g.radius → wkpBaseCoordinateCLM (-U) x-(-f x) ≤ boundarySizeGeometryConstant p g*dist x Q at hMinus
  filter_upwards [hPlus,hMinus,hBaseN] with x hu hd hn hx
  have hup := hu hx
  have hdown := hd hx
  rw [hn] at hdown
  exact abs_le.mpr ⟨by linarith,hup⟩

 theorem exists_actual_uniform_capped_common_center_boundary_size {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f b : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))) :
    ∃ r C : ℝ,0 < r ∧ 0 < C ∧ ∀ (ε L : ℝ),0 < ε → 0 < L →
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
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        ∀ Q ∈ frontier (D.carrier : Set (Space (m+1))) ∩ ball P r,
          dist x Q < r → |wkpBaseCoordinateCLM U x-f x| ≤ C*dist x Q := by
  obtain ⟨g⟩ := exists_actual_boundary_size_geometry D f b hf hb P hP
  let C := max 1 (boundarySizeGeometryConstant p g)
  refine ⟨g.radius,C,g.radius_pos,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro ε L hε hL U H hH htrace hweak
  let S : Set (Space (m+1)) := frontier (D.carrier : Set (Space (m+1))) ∩ ball P g.radius
  have hcenter : Continuous (fun q : S => (q : Space (m+1))) := continuous_subtype_val
  have hEach : ∀ q : S,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      dist x (q : Space (m+1)) < g.radius → |wkpBaseCoordinateCLM U x-f x| ≤
        boundarySizeGeometryConstant p g*dist x (q : Space (m+1)) :=
    fun q => actual_capped_two_sided_boundary_size_from_geometry D p hp f b hf hb P g ε L hε hL U H hH htrace hweak q q.property
  have hAll := local_boundary_size_bound_common_ae
    (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) (fun q : S => (q : Space (m+1))) hcenter
    (wkpBaseCoordinateCLM U) f (boundarySizeGeometryConstant p g) g.radius hEach
  filter_upwards [hAll] with x hx Q hQ hdist
  have hh := hx ⟨Q,hQ⟩ hdist
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) dist_nonneg)

end WeightedCalderon.CriticalRegularity
