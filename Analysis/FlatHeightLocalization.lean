module

public import CappedBoundaryChartHeight
public import HalfspaceNormalTraceBound

/-!
# Local flat height size, true compact localization, and native normal trace

A genuine compact cutoff removes the local-neighborhood restriction without
changing the height constant.  The actual lower-order base identity then
feeds the proved native H2 height-to-normal-trace theorem.  This auxiliary
adapter keeps the H2 state and its actual zero trace/base identity explicit;
the source capped chart-H2 constructor supplies them separately.
Author: Codex AI.  Reuse: actual native normal-trace
bound by Codex AI and attributed PDEAtlas trace tools.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

 theorem local_height_bound_compact_cutoff {m : ℕ}
    (v : Space (m+1) → ℝ) (z : Space (m+1)) (δ C : ℝ) (hC : 0 ≤ C)
    (η : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤)
    (hηsupport : tsupport η.toFun ⊆ ball z δ)
    (hηbound : ∀ y ∈ HalfSpace.upper (m+1),|η.toFun y|≤1)
    (hlocal : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ ball z δ → |v y|≤C*y (Fin.last m)) :
    ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |η.toFun y*v y|≤C*y (Fin.last m) := by
  filter_upwards [hlocal,ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper (m+1))]
    with y hy hyupper
  have hypos : 0 < y (Fin.last m) := by
    change 0 < y (PDE.Common.lastIndex (n := m+1)) at hyupper
    simpa [PDE.Common.lastIndex,Fin.last] using hyupper
  by_cases hyball : y ∈ ball z δ
  · calc
      |η.toFun y*v y|=|η.toFun y| * |v y| := abs_mul _ _
      _≤1*(C*y (Fin.last m)) := mul_le_mul (hηbound y hyupper) (hy hyball)
        (abs_nonneg _) (by norm_num)
      _=C*y (Fin.last m) := one_mul _
  · have hηzero : η.toFun y=0 := by
      by_contra hn
      exact hyball (hηsupport (subset_tsupport η.toFun hn))
    rw [hηzero,zero_mul,abs_zero]
    exact mul_nonneg hC hypos.le

 theorem localized_H2_normal_trace_bound_of_local_height {m : ℕ}
    (W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (htrace : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (v : Space (m+1) → ℝ) (z : Space (m+1)) (δ C : ℝ) (hC : 0 ≤ C)
    (η : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤)
    (hηsupport : tsupport η.toFun ⊆ ball z δ)
    (hηbound : ∀ y ∈ HalfSpace.upper (m+1),|η.toFun y|≤1)
    (hbase : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))] fun y => η.toFun y*v y)
    (hlocal : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ ball z δ → |v y|≤C*y (Fin.last m)) :
    ∀ᵐ y : Space m,
      |trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W) y|≤C := by
  apply WeightedCalderon.Extension.halfspace_H2_normal_trace_abs_le_of_height_bound W htrace hC
  have hcut := local_height_bound_compact_cutoff v z δ C hC η hηsupport hηbound hlocal
  filter_upwards [hbase,hcut] with y hy hb
  rwa [hy]

end WeightedCalderon.CriticalRegularity
