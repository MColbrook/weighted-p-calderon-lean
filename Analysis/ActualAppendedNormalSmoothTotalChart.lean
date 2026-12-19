module
public import SmoothTotalChartGerms
public import AppendSmoothSideChartAtlas
public import ChartPatchPhysicalGeometry

/-! At each genuine smooth boundary point, construct an ACTUAL operational
atlas containing a globally smooth total normal chart. The real local normal
factory supplies orthogonality on its ENTIRE true target; both global map
realizations preserve source/inverse germs, so the literal forward-adjoint
gradient orthogonality is transported, not assumed. The new chart is appended
with zero partition cutoff, retaining the old actual atlas.
Codex AI; attributed physical normal coordinates,
compact smooth germs, partial inverses and exact finite atlas assembly reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter SobolevSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_appended_euclidean_normal_smooth_total_chart
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (i : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => (A0.chart i) x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart i).symm y))
    (P : EuclideanSpace ℝ (Fin (m+1)))
    (hPs : P ∈ (A0.chart i).source) (hPb : P ∈ frontier Ω) :
    ∃ (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (j : Fin A.N),
      P ∈ (A.chart j).source ∧ (A.chart j) P = (A0.chart i) P ∧
      (A.chart j).source ⊆ (A0.chart i).source ∧
      ContDiff ℝ ∞ (fun x => (A.chart j) x) ∧
      ContDiff ℝ ∞ (fun y => (A.chart j).symm y) ∧
      (A.chart j) P (Fin.last m) = 0 ∧
      EqOn (fun y => (A.chart j).symm y) (fun y => (A0.chart i).symm y)
        ((A.chart j).target ∩ {y | y (Fin.last m) = 0}) ∧
      ∀ y ∈ (A.chart j).target,∀ k : Fin (m+1),k ≠ Fin.last m →
        ⟪chartGradientMap (A.chart j) y (EuclideanSpace.single k 1),
          chartGradientMap (A.chart j) y (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ = 0 := by
  classical
  obtain ⟨E0,hP0,hE0P,hE0s,hE0,hE0i,hSide0,hFace0,hOrth0⟩ :=
    exists_actual_euclidean_boundary_normal_gradient_chart A0 i hE hEi P hPs hPb
  obtain ⟨E,hPE,hEP,hEs,hEt,hEBs,hEBt,hEg,hEgi,hFE,hSE⟩ :=
    exists_actual_smooth_total_chart_germ_near_point E0 hE0 hE0i P hP0
  have hSide : ∀ x ∈ E.source,x ∈ Ω ↔ E x ∈ HalfSpace.upper (m+1) := by
    intro x hx
    have hEx : E x = E0 x := (hFE x hx).self_of_nhds
    rw [hEx]
    exact hSide0 x (hEs hx)
  have hFace : EqOn (fun y => E.symm y) (fun y => (A0.chart i).symm y)
      (E.target ∩ {y | y (Fin.last m) = 0}) := by
    intro y hy
    exact ((hSE y hy.1).self_of_nhds).trans (hFace0 ⟨hEt hy.1,hy.2⟩)
  have hGradientMap (y) (hy : y ∈ E.target)
      (v : EuclideanSpace ℝ (Fin (m+1))) :
      chartGradientMap E y v = chartGradientMap E0 y v := by
    have hInv : E.symm y = E0.symm y := (hSE y hy).self_of_nhds
    have hD := ((hFE (E.symm y) (E.map_target hy)).fderiv (𝕜 := ℝ)).self_of_nhds
    change (fderiv ℝ (fun x => E x) (E.symm y)).adjoint v =
      (fderiv ℝ (fun x => E0 x) (E0.symm y)).adjoint v
    rw [hD,hInv]
  have hOrth : ∀ y ∈ E.target,∀ k : Fin (m+1),k ≠ Fin.last m →
      ⟪chartGradientMap E y (EuclideanSpace.single k 1),
        chartGradientMap E y (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ = 0 := by
    intro y hy k hk
    rw [hGradientMap y hy,hGradientMap y hy]
    exact hOrth0 y (hEt hy) k hk
  have hPZero : E P (Fin.last m) = 0 :=
    actual_chart_normal_coordinate_zero_on_frontier Ω A0.isOpen E hEg.continuous
      (fun x hx => hSide x hx) P ⟨hPb,hPE⟩
  obtain ⟨A,j,ι,hN,hChart,hCut,hInterior,hOld⟩ :=
    exists_actual_atlas_with_appended_smooth_side_chart A0 E hEg hEgi hSide hEBt
  refine ⟨A,j,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hChart]
  · exact hPE
  · exact hEP.trans hE0P
  · exact hEs.trans hE0s
  · exact hEg
  · exact hEgi
  · exact hPZero
  · exact hFace
  · exact hOrth

end WeightedCalderon.CriticalRegularity
