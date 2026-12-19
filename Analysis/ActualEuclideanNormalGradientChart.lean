module
public import PhysicalNormalChartGradientOrthogonality

/-! A genuine Euclidean boundary normal chart with literal forward-adjoint
gradient orthogonality at EVERY target point is constructed from the actual
smooth boundary atlas. This specializes the attributed physical normal metric
factory and the proved dual-Gram conversion. Local smoothness is explicit;
no global smooth total-map extension or augmented atlas is silently inferred.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_euclidean_boundary_normal_gradient_chart
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (i : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => (A0.chart i) x))
    (hEi : ContDiff ℝ ∞ (fun x => (A0.chart i).symm x))
    (P : EuclideanSpace ℝ (Fin (m+1)))
    (hPs : P ∈ (A0.chart i).source) (hPb : P ∈ frontier Ω) :
    ∃ E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))),
      P ∈ E.source ∧ E P = (A0.chart i) P ∧
      E.source ⊆ (A0.chart i).source ∧
      ContDiffOn ℝ ∞ (fun x => E x) E.source ∧
      ContDiffOn ℝ ∞ (fun y => E.symm y) E.target ∧
      (∀ x ∈ E.source,x ∈ Ω ↔ 0 < E x (Fin.last m)) ∧
      EqOn (fun y => E.symm y) (fun y => (A0.chart i).symm y)
        (E.target ∩ {y | y (Fin.last m) = 0}) ∧
      ∀ y ∈ E.target,∀ j : Fin (m+1),j ≠ Fin.last m →
        ⟪PDE.Elliptic.Regularity.Quasilinear.chartGradientMap E y (EuclideanSpace.single j 1),
          PDE.Elliptic.Regularity.Quasilinear.chartGradientMap E y
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ = 0 := by
  letI : NeZero (m+1) := ⟨by omega⟩
  have hg : CalderonN.SmoothMetric (univ : Set (CalderonN.X (m+1)))
      (fun _ => (1 : CalderonN.Mat (m+1))) :=
    ⟨fun _ _ => contDiffOn_const,fun _ _ => Matrix.PosDef.one⟩
  obtain ⟨Φ,hq,hΦP,hPΦ,hTarget,hΦ,hΦi,hMetric,hBlock,hSide,hFace⟩ :=
    WeightedCalderon.GreenSource.exists_physical_boundary_normal_coordinates (A := A0) i hE hEi
      (fun _ => (1 : CalderonN.Mat (m+1))) hg P hPs hPb
  let E := Φ.symm
  have hEP : E P = (A0.chart i) P := by
    have hh := Φ.left_inv hq
    rw [hΦP] at hh
    exact hh
  have hSmoothE : ContDiffOn ℝ ∞ (fun x => E x) E.source := hΦi
  have hSmoothS : ContDiffOn ℝ ∞ (fun y => E.symm y) E.target := by
    simpa only [E,OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.symm_target] using hΦ
  have hNormal : CalderonPatch.HasNormalMetricBlock (Fin.last m)
      (CalderonN.pullbackMetric (fun _ => (1 : CalderonN.Mat (m+1))) (fun y => E.symm y)) E.target := by
    simpa only [E,OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.symm_target] using hBlock
  refine ⟨E,hPΦ,hEP,hTarget,hSmoothE,hSmoothS,?_,?_,?_⟩
  · intro x hx
    have hy : E x ∈ Φ.source := Φ.symm.map_source hx
    have hh := hSide (E x) hy
    simpa only [E,Φ.right_inv hx] using hh
  · simpa only [E,OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.symm_target] using hFace
  · exact actual_chart_gradient_normal_orthogonal_of_euclidean_inverse_normal_metric E
      (hSmoothE.of_le (by simp)) (hSmoothS.of_le (by simp)) (Fin.last m) hNormal

end WeightedCalderon.CriticalRegularity
