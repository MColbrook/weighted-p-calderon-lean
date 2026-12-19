module
public import GeometricTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.LocalizedPullback

/-! Genuine zero ambient volume of the physical boundary. Finite chart
coverage is DERIVED from the actual partition of unity; chart membership
and the proved quasi-measure-preserving change of variables pull the
flat null face back to each chart. No dense-open-to-a.e. inference occurs.
Codex AI, reusing PDEAtlas C1 atlas geometry and
change of variables, and Mathlib finite a.e. intersections (Apache-2.0). -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.Trace.C1 SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {n : ℕ} [Fact (0 < n)] {Ω : Set (ℝ^n)}
variable [A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]

theorem volume_frontier_of_C1ExtensionAtlas :
    (volume : Measure (ℝ^n)) (frontier Ω)=0 := by
  have hlocal : ∀ i : Fin A.N,
      ∀ᵐ x ∂(volume : Measure (ℝ^n)),
        x∈(A.chart i).source → x∉frontier Ω := by
    intro i
    have hflat : ∀ᵐ y ∂SobolevSpace.domainMeasure n (A.chart i).target,
        y∉SobolevSpace.HalfSpace.boundary n :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (SobolevSpace.HalfSpace.volume_boundary (n := n)))
    have hp := (quasiMeasurePreserving_partialHomeomorph
      (A.chart_contDiff i) (A.chart_symm_contDiff i)).ae hflat
    have hg := (ae_restrict_iff' (A.chart i).open_source.measurableSet).mp hp
    filter_upwards [hg] with x hx hsource hfront
    exact hx hsource ((chart_mem_boundary_iff (n := n) (Ω := Ω) i hsource).mpr hfront)
  have hall : ∀ᵐ x ∂(volume : Measure (ℝ^n)),∀ i : Fin A.N,
      x∈(A.chart i).source → x∉frontier Ω :=
    (ae_all_iff).mpr hlocal
  apply compl_mem_ae_iff.mp
  filter_upwards [hall] with x hx hfront
  obtain ⟨i,hxi⟩ := exists_chart_source_of_mem_frontier (n := n) (Ω := Ω) hfront
  exact hx i hxi hfront

theorem volume_frontier_smoothBoundedDomain {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) :
    (volume : Measure (Space (m+1))) (frontier (D.carrier : Set (Space (m+1))))=0 := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  letI := D.geometricAtlas
  exact volume_frontier_of_C1ExtensionAtlas

end WeightedCalderon.PhysicalExterior
