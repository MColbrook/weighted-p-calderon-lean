module
public import PhysicalChartWaveData
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal
public import Proof.CalderonPatch.BoundaryNormalMetric
public import Proof.CalderonPatch.BoundaryNormalLaplacian
public import Proof.CalderonN.LocalChartExtension

/-! Actual physical boundary-normal metric coordinates from a genuine
smooth boundary chart. Inverse derivative nondegeneracy is proved from
the atlas identities. A genuine smooth SPD metric germ is extended by
the attributed cutoff theorem, then actual Euclidean geodesic coordinates
are constructed. The original physical pullback metric has the normal
block, the face is fixed, and the physical inward side is proved.
No manifold-with-boundary on the whole closure, DirichletData, desired
coordinate/isometry certificate or PDE boundary regularity is supplied.
New assembly by Codex AI; attributed pinned PDEAtlas
inverse calculus and OpenAICalderon SPD/geodesic/normal proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]
local instance physicalNormalPositiveDim : Fact (0 < m+1) := ⟨by omega⟩
local instance physicalNormalNonzeroDim : NeZero (m+1) := ⟨by omega⟩

theorem chart_inverse_coordinateJacobian_det_ne_zero (i : Fin A.N)
    (y : Space (m+1)) (hy : y ∈ (A.chart i).target) :
    (CalderonN.coordinateJacobian (fun z => (A.chart i).symm z) y).det ≠ 0 := by
  have hcomp := fderiv_chart_comp_fderiv_chart_symm i ((A.chart i).map_target hy)
  rw [(A.chart i).right_inv hy] at hcomp
  have hinj : Function.Injective (fderiv ℝ (fun z => (A.chart i).symm z) y) := by
    intro v w hvw
    have hh := congrArg (fderiv ℝ (fun z => (A.chart i) z) ((A.chart i).symm y)) hvw
    change ((fderiv ℝ (fun z => (A.chart i) z) ((A.chart i).symm y)).comp
      (fderiv ℝ (fun z => (A.chart i).symm z) y)) v =
      ((fderiv ℝ (fun z => (A.chart i) z) ((A.chart i).symm y)).comp
      (fderiv ℝ (fun z => (A.chart i).symm z) y)) w at hh
    simpa only [hcomp,ContinuousLinearMap.id_apply] using hh
  exact CalderonN.coordinateJacobian_det_ne_zero
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

theorem exists_physical_chart_normal_metric (i : Fin A.N)
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (P : Space (m+1)) (hPs : P ∈ (A.chart i).source) (hPb : P ∈ frontier Ω) :
    ∃ e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
      (A.chart i) P ∈ e.source ∧
      EqOn e id (e.source ∩ {x | x (Fin.last m)=0}) ∧
      e.target ⊆ (A.chart i).target ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x∈e.source,(0<e x (Fin.last m) ↔ 0<x (Fin.last m)) ∧
        (0≤e x (Fin.last m) ↔ 0≤x (Fin.last m))) ∧
      CalderonN.SmoothMetric e.source
        (CalderonN.pullbackMetric (CalderonN.pullbackMetric g (fun z => (A.chart i).symm z)) e) ∧
      CalderonPatch.HasNormalMetricBlock (Fin.last m)
        (CalderonN.pullbackMetric (CalderonN.pullbackMetric g (fun z => (A.chart i).symm z)) e)
        e.source ∧
      (∀ x∈e.source,(A.chart i).symm (e x) ∈ (A.chart i).source) ∧
      (∀ x∈e.source,(A.chart i).symm (e x) ∈ Ω ↔ 0<x (Fin.last m)) ∧
      ∀ x∈e.source,x (Fin.last m)=0 → (A.chart i).symm (e x)=(A.chart i).symm x := by
  let F := fun z => (A.chart i).symm z
  let flatg := CalderonN.pullbackMetric g F
  have hflat : CalderonN.SmoothMetric (A.chart i).target flatg :=
    CalderonN.smoothMetric_pullbackMetric hg hs (fun _ _ => mem_univ _)
      (fun y hy => chart_inverse_coordinateJacobian_det_ne_zero i y hy)
  let q := (A.chart i) P
  have hqT : q ∈ (A.chart i).target := (A.chart i).map_source hPs
  have hq0 : q (Fin.last m)=0 := by
    have hh := (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
    simpa [q,PDE.Common.lastIndex,Fin.last] using hh
  obtain ⟨G,hG,hGflat⟩ := CalderonN.exists_global_chart_metric (A.chart i).open_target
    (isCompact_singleton (x := q)) (singleton_subset_iff.mpr hqT) hflat
  have hNear : ∀ᶠ y in 𝓝 q,y ∈ (A.chart i).target := (A.chart i).open_target.mem_nhds hqT
  obtain ⟨V,hgood,hV,hqV⟩ := _root_.eventually_nhds_iff.mp
    (hNear.and (hGflat q (mem_singleton q)))
  obtain ⟨e,hqe,hface,hEV,hE,hEi,hside,hpull,hblock⟩ :=
    CalderonPatch.exists_boundaryNormalMetric hG hq0 hV hqV
  have ht : e.target ⊆ (A.chart i).target := fun y hy => (hgood y (hEV hy)).1
  have heq : EqOn (CalderonN.pullbackMetric G e) (CalderonN.pullbackMetric flatg e) e.source := by
    intro x hx
    change (CalderonN.coordinateJacobian e x)ᵀ * G (e x) * CalderonN.coordinateJacobian e x =
      (CalderonN.coordinateJacobian e x)ᵀ * flatg (e x) * CalderonN.coordinateJacobian e x
    rw [(hgood (e x) (hEV (e.map_source hx))).2]
  have hactual : CalderonN.SmoothMetric e.source (CalderonN.pullbackMetric flatg e) := by
    refine ⟨fun j k => (hpull.1 j k).congr (fun x hx => ?_),fun x hx => ?_⟩
    · exact congrFun (congrFun (heq hx).symm j) k
    · rw [← heq hx]
      exact hpull.2 x hx
  have hnormal : CalderonPatch.HasNormalMetricBlock (Fin.last m)
      (CalderonN.pullbackMetric flatg e) e.source := by
    intro x hx j
    rw [← heq hx]
    by_cases hj : j=Fin.last m
    · subst j
      simpa using (hblock x hx).1
    · simpa only [ite_eq_right (Ne.symm hj)] using (hblock x hx).2 j hj
  have hphys (x : Space (m+1)) (hx : x ∈ e.source) :
      (A.chart i).symm (e x) ∈ (A.chart i).source := (A.chart i).map_target (ht (e.map_source hx))
  refine ⟨e,hqe,hface,ht,hE,hEi,hside,hactual,hnormal,hphys,?_,?_⟩
  · intro x hx
    have hh : (A.chart i).symm (e x) ∈ Ω ↔ 0<e x (Fin.last m) := by
      simpa [HalfSpace.upper,PDE.Common.lastIndex,Fin.last,
        (A.chart i).right_inv (ht (e.map_source hx))] using
        A.chart_mem_iff_upper i ((A.chart i).symm (e x)) (hphys x hx)
    exact hh.trans (hside x hx).1
  · intro x hx hz
    exact congrArg (fun z => (A.chart i).symm z) (hface ⟨hx,hz⟩)

end WeightedCalderon.GreenSource
