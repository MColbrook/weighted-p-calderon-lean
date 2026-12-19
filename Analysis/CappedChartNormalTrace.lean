module

public import CappedNativeChartH2
public import FlatHeightLocalization

/-!
# Uniform native normal trace from the genuine source capped PDE

One source-derived radius and normal-trace cap are chosen before every
positive regularization parameter and every already chosen weak affine
Dirichlet state.  The actual shifted chart-H2 state, zero trace, literal
cutoff base identity and tangential derivative zero traces are constructed
from that state's true PDE.  Actual common-center barriers, inverse-face
projection and AE chart transport supply its height bound.  Genuine H2
trace transfer then bounds its inward weak normal derivative.  No H2
unknown, gradient C0, normal-trace or height certificate is supplied.
Author: Codex AI.  Reuse: attributed source barriers,
PDEAtlas actual nonlinear chart-H2, and the proved native trace bound by
Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_original_weight_uniform_capped_chart_normal_trace {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (a : Fin A.N) (hPe : P ∈ (A.chart a).source)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (hside : ∀ x ∈ (A.chart a).source,x ∈ D.carrier ↔ 0 < A.chart a x (Fin.last m))
    (hface : A.chart a P (Fin.last m)=0) :
    ∃ δ C : ℝ,0 < δ ∧ 0 < C ∧
      ∀ η : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤,
      tsupport η.toFun ⊆ ball (A.chart a P) δ →
      tsupport η.toFun ⊆ (A.chart a).target →
      (∀ y ∈ HalfSpace.upper (m+1),|η.toFun y|≤1) →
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
  obtain ⟨δ,C,hδ,hC,hheight⟩ := exists_actual_original_weight_capped_chart_height_size
    D p hp γ hγ f hf P hP (A.chart a) hPe he hei hside hface
  refine ⟨δ,C,hδ,hC,?_⟩
  intro η hηball hηtarget hηbound ε L hε hL U H hH htrace hweak
  obtain ⟨W,hWtrace,hWbase,hWtan⟩ := exists_actual_original_weight_capped_shifted_chart_H2
    D A a (he.of_le (by simp)) (hei.of_le (by simp)) η hηtarget hηbound
      p ε L hp hε hL γ hγ f hf H U hH htrace hweak
  refine ⟨W,hWtrace,hWbase,hWtan,?_⟩
  apply localized_H2_normal_trace_bound_of_local_height W hWtrace
    (fun y => wkpBaseCoordinateCLM U ((A.chart a).symm y)-f ((A.chart a).symm y))
      (A.chart a P) δ C hC.le η hηball hηbound hWbase
  have hh := hheight ε L hε hL U H hH htrace hweak
  simpa [SobolevSpace.domainMeasure,HalfSpace.upper,PDE.Common.lastIndex,Fin.last] using hh

end WeightedCalderon.CriticalRegularity
