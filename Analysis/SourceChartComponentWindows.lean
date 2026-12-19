module

public import SourceCappedNormalTrace
public import ShiftedChartComponent

/-!
# Uniform physical-component trace windows in EVERY actual source chart

The given genuine smooth atlas chart can be any chart containing the
selected boundary point. The actual original-weight barrier, chart-H2,
tangential-zero and normal-trace constructors prove a physical-component
window for THAT chart. Its positive radius/cutoff/trace cap precede all
positive caps and every already chosen weak affine state. This supplies
the per-chart windows needed for genuine finite-atlas tail refinement;
it does not assume that earlier point-selected windows already cover
an entire fixed atlas cutoff. No supplied regularity/trace certificate.
Author: Codex AI; reuse the independently reviewed
source barriers and normal8/component4 algorithms, preserving attribution.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_uniform_capped_chart_component_traces {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (a : Fin A.N) (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (hPe : P ∈ (A.chart a).source) :
    ∃ (r C : ℝ) (ξ : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤),
        0 < r ∧ 0 < C ∧
        tsupport ξ.toFun ⊆ (A.chart a).target ∧
        (∀ y ∈ closedBall (A.chart a P) r,ξ.toFun y=1) ∧
        (∀ y,0 ≤ ξ.toFun y ∧ ξ.toFun y≤1) ∧
        ∀ (ε L : ℝ),0 < ε → 0 < L →
        ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
        ∀ htrace : U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
          (Ω := (D.carrier : Set (Space (m+1)))),
        (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          Integrable (nativeCappedFluxPair p γ ε L U Z)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
        ∃ Z : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
          (∀ i,(wkpBaseCoordinateCLM (Z i) : Space (m+1) → ℝ)
            =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
              fun y => ξ.toFun y*derivCoordCLM i
                (⟨U-H,htrace⟩ : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1)))) ((A.chart a).symm y)) ∧
          ∀ i,∀ᵐ y : Space m,|trace m (Z i) y|≤C := by
  classical
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  have hside : ∀ x ∈ (A.chart a).source,x ∈ D.carrier ↔ 0 < A.chart a x (Fin.last m) := by
    intro x hx
    simpa [HalfSpace.upper,PDE.Common.lastIndex,Fin.last] using A.chart_mem_iff_upper a x hx
  have hface : A.chart a P (Fin.last m)=0 := by
    have hh := (SobolevSpace.Trace.C1.chart_mem_boundary_iff a hPe).mpr hP
    simpa [HalfSpace.boundary,PDE.Common.lastIndex,Fin.last] using hh
  obtain ⟨δ,C0,hδ,hC0,hbuild0⟩ := exists_actual_original_weight_uniform_capped_chart_normal_trace
    D p hp γ hγ f hf P hP A a hPe he hei hside hface
  obtain ⟨d,hd,hdt⟩ := Metric.isOpen_iff.mp (A.chart a).open_target _ ((A.chart a).map_source hPe)
  let r : ℝ := min δ d/4
  have hr : 0 < r := by dsimp [r];positivity
  have hRδ : 2*r ≤ δ := by dsimp [r];linarith [min_le_left δ d]
  have hRd : 2*r ≤ d := by dsimp [r];linarith [min_le_right δ d]
  obtain ⟨_,_,_,_,hcutη⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  obtain ⟨η,hηsupp,hηone,hηrange,_,_⟩ := hcutη (A.chart a P) r (2*r) hr (by linarith)
  have hηδ : tsupport η.toFun ⊆ ball (A.chart a P) δ := hηsupp.trans (ball_subset_ball hRδ)
  have hηtarget : tsupport η.toFun ⊆ (A.chart a).target :=
    hηsupp.trans ((ball_subset_ball hRd).trans hdt)
  have hηbound : ∀ y ∈ HalfSpace.upper (m+1),|η.toFun y|≤1 := by
    intro y hy
    rw [abs_of_nonneg (hηrange y).1]
    exact (hηrange y).2
  have hbuild := hbuild0 η hηδ hηtarget hηbound
  obtain ⟨_,_,_,_,hcut⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  obtain ⟨ξ,hξball,hξone,hξrange,_,_⟩ := hcut (A.chart a P) (r/4) (r/2) (by positivity) (by linarith)
  have hξK : tsupport ξ.toFun ⊆ ball (A.chart a P) r :=
    hξball.trans (ball_subset_ball (by linarith))
  have hcore : ∀ y ∈ ball (A.chart a P) r,η.toFun =ᶠ[nhds y] 1 := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hηone z (ball_subset_closedBall hz)
  have hξtarget : tsupport ξ.toFun ⊆ (A.chart a).target := by
    intro y hy
    apply hηtarget
    apply subset_tsupport η.toFun
    change η.toFun y ≠ 0
    rw [(hcore y (hξK hy)).eq_of_nhds]
    norm_num
  have hbudgets (i : Fin (m+1)) := exists_actual_chartJacobian_combination_trace_bound
    (A.chart a) he hei ξ i
  choose B hB hBudget using hbudgets
  let M : ℝ := 1+∑ i : Fin (m+1),B i
  have hM : 0 < M := by
    dsimp [M]
    have hs : 0 ≤ ∑ i : Fin (m+1),B i := Finset.sum_nonneg fun i _ => (hB i).le
    linarith
  have hBi (i : Fin (m+1)) : B i ≤ M := by
    have hs : B i ≤ ∑ j : Fin (m+1),B j :=
      Finset.single_le_sum (fun j _ => (hB j).le) (Finset.mem_univ i)
    dsimp [M]
    linarith
  refine ⟨r/4,M*C0,ξ,by positivity,mul_pos hM hC0,hξtarget,hξone,hξrange,?_⟩
  intro ε L hε hL U H hH htrace hweak
  obtain ⟨W,hWtrace,hWbase,hWtan,hWnormal⟩ := hbuild ε L hε hL U H hH htrace hweak
  let Z (i : Fin (m+1)) := compactGradientCombination
    (chartCoordinateCutoffTest (A.chart a) he hei ξ i) W
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex,Fin.last]
  have htan : ∀ j : Fin (m+1),j ≠ Fin.last m → partialDerivCLM j W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
    intro j hj
    exact hWtan j (by simpa only [hlast] using hj)
  have hn : ∀ᵐ y : Space m,|trace m (partialDerivCLM (Fin.last m) W) y|≤C0 := by
    simpa only [hlast] using hWnormal
  refine ⟨Z,?_,?_⟩
  · intro i
    exact actual_shifted_chart_combination_physical_component A a he hei η ξ hηtarget
      U H f hH htrace W hWbase hξK hcore i
  · intro i
    filter_upwards [hBudget i C0 W htan hn] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right (hBi i) hC0.le)

end WeightedCalderon.CriticalRegularity
