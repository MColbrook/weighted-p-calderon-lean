module
public import SmoothPhysicalAtlas
public import SourceConstructedNormalPhysicalBoundaryExtension

/-! The ACTUAL operational atlas covers every true frontier point, even though
its class records the partition identity initially only in the open domain.
Continuity passes that exact finite sum to the closure; the interior cutoff
vanishes at the frontier, so at least one genuine boundary chart is active.
No boundary cover certificate is supplied.
Codex AI; PDEAtlas actual partition fields and
Mathlib closure-order/finite-sum support facts are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory SobolevSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem actual_operational_atlas_frontier_covered_by_chart_sources
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) :
    ∀ P ∈ frontier Ω,∃ i : Fin A.N,P ∈ (A.chart i).source := by
  classical
  intro P hP
  have hCont : Continuous (fun x => A.interiorCutoff.toFun x+
      ∑ i,(A.boundaryCutoff i).toFun x) :=
    A.interiorCutoff.continuous.add
      (continuous_finset_sum _ (fun i _ => (A.boundaryCutoff i).continuous))
  have hCl : closure Ω ⊆ {x | A.interiorCutoff.toFun x+
      ∑ i,(A.boundaryCutoff i).toFun x = 1} :=
    closure_minimal (fun x hx => A.cutoff_sum_eq_one x hx)
      (isClosed_eq hCont continuous_const)
  have hSum : A.interiorCutoff.toFun P+∑ i,(A.boundaryCutoff i).toFun P = 1 :=
    hCl hP.1
  have hNotΩ : P ∉ Ω := by
    have hh : P ∉ interior Ω := hP.2
    simpa only [A.isOpen.interior_eq] using hh
  have hInterior : A.interiorCutoff.toFun P = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hNotΩ (A.interiorCutoff_support h))
  rw [hInterior,zero_add] at hSum
  by_contra hNone
  have hNot : ∀ i : Fin A.N,P ∉ (A.chart i).source := by
    simpa only [not_exists] using hNone
  have hZero (i : Fin A.N) : (A.boundaryCutoff i).toFun P = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hNot i (A.boundaryCutoff_support i h))
  have hz : (∑ i,(A.boundaryCutoff i).toFun P) = 0 :=
    Finset.sum_eq_zero (fun i _ => hZero i)
  rw [hz] at hSum
  norm_num at hSum

end WeightedCalderon.CriticalRegularity
