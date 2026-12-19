module

public import CappedChartNormalTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry

/-!
# Source-only uniform capped boundary normal trace on actual nontrivial charts

The genuine smooth boundary constructs one finite operational atlas with
smooth total chart/inverse representatives.  Its actual partition proves
coverage of EVERY physical boundary point.  A true compact cutoff equals
one on a positive chart ball.  For that fixed source geometry, the normal
trace cap precedes every epsilon,L and every already chosen native weak
Dirichlet state.  The H2 chart graph and its true tangential zero traces
are conclusions.  No chart, cutoff, geometry, H2 state, height or normal-
trace certificate is assumed.  Author: Codex AI.
Reuse: attributed pinned PDEAtlas actual graph-atlas construction/coverage,
proved source barriers and genuine native H2/trace assemblies.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_source_uniform_capped_normal_trace {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))),
      (∀ a,ContDiff ℝ ∞ (A.chart a)) ∧ (∀ a,ContDiff ℝ ∞ (A.chart a).symm) ∧
      ∀ P ∈ frontier (D.carrier : Set (Space (m+1))),
      ∃ (a : Fin A.N) (r C : ℝ)
        (η : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤),
        P ∈ (A.chart a).source ∧ A.chart a P (Fin.last m)=0 ∧
        0 < r ∧ 0 < C ∧
        tsupport η.toFun ⊆ ball (A.chart a P) (2*r) ∧
        tsupport η.toFun ⊆ (A.chart a).target ∧
        (∀ y ∈ closedBall (A.chart a P) r,η.toFun y=1) ∧
        (∀ y,0 ≤ η.toFun y ∧ η.toFun y≤1) ∧
        ∀ (ε L : ℝ),0 < ε → 0 < L →
        ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
        U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
          (Ω := (D.carrier : Set (Space (m+1)))) →
        (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          Integrable (nativeCappedFluxPair p γ ε L U Z)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
        ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
          lowerOrderCLM (by omega : 1 ≤ 2) W ∈
            (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule ∧
          (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : Space (m+1) → ℝ)
            =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
              (fun y => η.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-f ((A.chart a).symm y))) ∧
          (∀ k : Fin (m+1),k ≠ PDE.Common.lastIndex (n := m+1) →
            partialDerivCLM k W ∈ (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule) ∧
          ∀ᵐ y : Space m,
            |trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W) y|≤C := by
  obtain ⟨A,hA,hAi⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  refine ⟨A,hA,hAi,?_⟩
  intro P hP
  obtain ⟨a,hPe⟩ := SobolevSpace.Trace.C1.exists_chart_source_of_mem_frontier hP
  have hside : ∀ x ∈ (A.chart a).source,x ∈ D.carrier ↔ 0 < A.chart a x (Fin.last m) := by
    intro x hx
    simpa [HalfSpace.upper,PDE.Common.lastIndex,Fin.last] using A.chart_mem_iff_upper a x hx
  have hface : A.chart a P (Fin.last m)=0 := by
    have hh := (SobolevSpace.Trace.C1.chart_mem_boundary_iff a hPe).mpr hP
    simpa [HalfSpace.boundary,PDE.Common.lastIndex,Fin.last] using hh
  obtain ⟨δ,C,hδ,hC,hbuild⟩ := exists_actual_original_weight_uniform_capped_chart_normal_trace
    D p hp γ hγ f hf P hP A a hPe (hA a) (hAi a) hside hface
  obtain ⟨d,hd,hdt⟩ := Metric.isOpen_iff.mp (A.chart a).open_target _ ((A.chart a).map_source hPe)
  let r : ℝ := min δ d/4
  have hr : 0 < r := by dsimp [r];positivity
  have hRδ : 2*r ≤ δ := by dsimp [r];linarith [min_le_left δ d]
  have hRd : 2*r ≤ d := by dsimp [r];linarith [min_le_right δ d]
  obtain ⟨_,_,_,_,hcut⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := m+1)
  obtain ⟨η,hηsupp,hηone,hηrange,_,_⟩ := hcut (A.chart a P) r (2*r) hr (by linarith)
  have hηδ : tsupport η.toFun ⊆ ball (A.chart a P) δ := hηsupp.trans (ball_subset_ball hRδ)
  have hηtarget : tsupport η.toFun ⊆ (A.chart a).target :=
    hηsupp.trans ((ball_subset_ball hRd).trans hdt)
  have hηbound : ∀ y ∈ HalfSpace.upper (m+1),|η.toFun y|≤1 := by
    intro y hy
    rw [abs_of_nonneg (hηrange y).1]
    exact (hηrange y).2
  exact ⟨a,r,C,η,hPe,hface,hr,hC,hηsupp,hηtarget,hηone,hηrange,
    hbuild η hηδ hηtarget hηbound⟩

end WeightedCalderon.CriticalRegularity
