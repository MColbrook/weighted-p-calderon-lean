module
public import PhysicalChartNormalMetric

/-! A genuine smooth physical boundary-normal local diffeomorphism.
The nested geodesic metric is identified with the literal pullback under
the SINGLE composed physical coordinate map by the actual derivative chain
rule and finite-matrix algebra. Its smooth inverse, fixed boundary face,
physical target, point and inward side are proved. No native closure
manifold, supplied isometry/normal-coordinate certificate, boundary energy
expansion or nonlinear boundary regularity is assumed.
New Codex AI assembly retaining the attributed
PDEAtlas atlas and OpenAICalderon actual geodesic/SPD foundations. -/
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

theorem metric_pullback_comp_point {n : ℕ} [NeZero n]
    (g : CalderonN.MetricField n) (F e : CalderonN.X n → CalderonN.X n) (x : CalderonN.X n)
    (hF : DifferentiableAt ℝ F (e x)) (he : DifferentiableAt ℝ e x) :
    CalderonN.pullbackMetric g (F ∘ e) x=
      CalderonN.pullbackMetric (CalderonN.pullbackMetric g F) e x := by
  have hj : CalderonN.coordinateJacobian (F ∘ e) x=
      CalderonN.coordinateJacobian F (e x)*CalderonN.coordinateJacobian e x := by
    change CalderonN.coordinateMatrix (fderiv ℝ (F ∘ e) x)=
      CalderonN.coordinateMatrix (fderiv ℝ F (e x))*CalderonN.coordinateMatrix (fderiv ℝ e x)
    rw [fderiv_comp x hF he,CalderonN.coordinateMatrix_comp]
  simp only [CalderonN.pullbackMetric,hj,Function.comp_apply,Matrix.transpose_mul,Matrix.mul_assoc]

variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]
local instance physicalNormalCoordinateDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_physical_boundary_normal_coordinates (i : Fin A.N)
    (he : ContDiff ℝ ∞ (fun z => (A.chart i) z))
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (P : Space (m+1)) (hPs : P ∈ (A.chart i).source) (hPb : P ∈ frontier Ω) :
    ∃ Φ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
      (A.chart i) P ∈ Φ.source ∧ Φ ((A.chart i) P)=P ∧ P∈Φ.target ∧
      Φ.target ⊆ (A.chart i).source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      CalderonN.SmoothMetric Φ.source (CalderonN.pullbackMetric g Φ) ∧
      CalderonPatch.HasNormalMetricBlock (Fin.last m) (CalderonN.pullbackMetric g Φ) Φ.source ∧
      (∀ x∈Φ.source,Φ x∈Ω ↔ 0<x (Fin.last m)) ∧
      EqOn Φ (fun x => (A.chart i).symm x) (Φ.source ∩ {x | x (Fin.last m)=0}) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨e,hqe,hface,ht,hE,hEi,hside,hG,hN,hphys,hiff,hFace⟩ :=
    exists_physical_chart_normal_metric i hs g hg P hPs hPb
  let Φ := e.trans (A.chart i).symm
  have hS : Φ.source=e.source := by
    ext x
    change (x∈e.source ∧ e x∈(A.chart i).target) ↔ x∈e.source
    exact ⟨fun h => h.1,fun h => ⟨h,ht (e.map_source h)⟩⟩
  have hT : Φ.target ⊆ (A.chart i).source := by
    intro x hx
    change x∈(A.chart i).source ∧ (A.chart i) x∈e.target at hx
    exact hx.1
  have hq0 : (A.chart i) P (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  have hq : (A.chart i) P∈Φ.source := by rw [hS];exact hqe
  have hΦP : Φ ((A.chart i) P)=P := by
    change (A.chart i).symm (e ((A.chart i) P))=P
    rw [hface ⟨hqe,hq0⟩]
    simpa only [id_eq] using (A.chart i).left_inv hPs
  have hPT : P∈Φ.target := by
    simpa only [hΦP] using Φ.map_source hq
  have hΦ : ContDiffOn ℝ ∞ Φ Φ.source := by
    rw [hS]
    change ContDiffOn ℝ ∞ (fun x => (A.chart i).symm (e x)) e.source
    exact hs.comp_contDiffOn hE
  have hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target := by
    change ContDiffOn ℝ ∞ (fun x => e.symm ((A.chart i) x)) Φ.target
    apply hEi.comp he.contDiffOn
    intro x hx
    change x∈(A.chart i).source ∧ (A.chart i) x∈e.target at hx
    exact hx.2
  have hEq : EqOn (CalderonN.pullbackMetric g Φ)
      (CalderonN.pullbackMetric (CalderonN.pullbackMetric g (fun z => (A.chart i).symm z)) e)
      Φ.source := by
    intro x hx
    have hxE : x∈e.source := by simpa only [hS] using hx
    change CalderonN.pullbackMetric g ((fun z => (A.chart i).symm z) ∘ e) x=_
    exact metric_pullback_comp_point g (fun z => (A.chart i).symm z) e x
      (hs.differentiable (by simp) (e x))
      ((hE.contDiffAt (e.open_source.mem_nhds hxE)).differentiableAt (by simp))
  have hNested : CalderonN.SmoothMetric Φ.source
      (CalderonN.pullbackMetric (CalderonN.pullbackMetric g (fun z => (A.chart i).symm z)) e) := by
    simpa only [hS] using hG
  have hActual : CalderonN.SmoothMetric Φ.source (CalderonN.pullbackMetric g Φ) := by
    refine ⟨fun j k => (hNested.1 j k).congr (fun x hx => ?_),fun x hx => ?_⟩
    · exact congrFun (congrFun (hEq hx) j) k
    · rw [hEq hx]
      exact hNested.2 x hx
  refine ⟨Φ,hq,hΦP,hPT,hT,hΦ,hΦi,hActual,?_,?_,?_⟩
  · intro x hx j
    rw [hEq hx]
    exact hN x (by simpa only [hS] using hx) j
  · intro x hx
    exact hiff x (by simpa only [hS] using hx)
  · intro x hx
    exact hFace x (by simpa only [hS] using hx.1) hx.2

end WeightedCalderon.GreenSource
