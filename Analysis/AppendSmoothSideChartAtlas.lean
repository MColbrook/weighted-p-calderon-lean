module
public import SourceActualPhysicalScalarBoundaryExtension

/-! Append one genuine globally smooth side chart to an actual operational
atlas. Existing charts/interior/boundary cutoffs are retained literally under
the true finite embedding; the NEW partition cutoff is zero, so the original
proved partition sum remains exact. This permits local normal charts to be
used in the actual weak-PDE machinery without pretending every old chart was
normal, or supplying a new partition certificate.
Codex AI; pinned Mathlib Fin sum/case APIs and
PDEAtlas's actual C1ExtensionAtlas data structure are reused/attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_atlas_with_appended_smooth_side_chart
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω)
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x))
    (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (hSide : ∀ x ∈ E.source,x ∈ Ω ↔ E x ∈ HalfSpace.upper n)
    (hBound : Bornology.IsBounded E.target) :
    ∃ (A' : SobolevSpace.Boundary.C1ExtensionAtlas n Ω)
      (j : Fin A'.N) (ι : Fin A.N ↪ Fin A'.N),
      A'.N = A.N+1 ∧ A'.chart j = E ∧ A'.boundaryCutoff j = 0 ∧
      A'.interiorCutoff = A.interiorCutoff ∧
      ∀ i,A'.chart (ι i) = A.chart i ∧
        A'.boundaryCutoff (ι i) = A.boundaryCutoff i := by
  classical
  let charts : Fin (A.N+1) →
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Fin.lastCases E A.chart
  let cuts : Fin (A.N+1) →
      _root_.TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    Fin.lastCases 0 A.boundaryCutoff
  let A' : SobolevSpace.Boundary.C1ExtensionAtlas n Ω := {
    isOpen := A.isOpen
    bounded := A.bounded
    N := A.N+1
    chart := charts
    chart_contDiff := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hE.of_le (by simp)
      · simpa only [charts,Fin.lastCases_castSucc] using A.chart_contDiff j
    chart_symm_contDiff := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hEi.of_le (by simp)
      · simpa only [charts,Fin.lastCases_castSucc] using A.chart_symm_contDiff j
    chart_mem_iff_upper := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hSide
      · simpa only [charts,Fin.lastCases_castSucc] using A.chart_mem_iff_upper j
    chart_target_bounded := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [charts,Fin.lastCases_last] using hBound
      · simpa only [charts,Fin.lastCases_castSucc] using A.chart_target_bounded j
    interiorCutoff := A.interiorCutoff
    interiorCutoff_support := A.interiorCutoff_support
    boundaryCutoff := cuts
    boundaryCutoff_support := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [charts,cuts]
      · simpa only [charts,cuts,Fin.lastCases_castSucc] using A.boundaryCutoff_support j
    cutoff_sum_eq_one := by
      intro x hx
      rw [Fin.sum_univ_castSucc]
      have hz : (cuts (Fin.last A.N)).toFun x = 0 := by simp [cuts]
      rw [hz,add_zero]
      simpa only [cuts,Fin.lastCases_castSucc] using A.cutoff_sum_eq_one x hx }

  refine ⟨A',Fin.last A.N,Fin.castSuccEmb,by rfl,?_,?_,rfl,?_⟩
  · exact Fin.lastCases_last
  · exact Fin.lastCases_last
  · intro i
    exact ⟨Fin.lastCases_castSucc i,Fin.lastCases_castSucc i⟩

end WeightedCalderon.CriticalRegularity
