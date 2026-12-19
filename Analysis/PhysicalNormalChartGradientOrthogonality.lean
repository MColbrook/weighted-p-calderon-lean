module
public import UnitNormalDualGram
public import PhysicalBoundaryNormalCoordinates
public import ChartGradientRange
public import Proof.CalderonN.LinearMetric

/-! The actual Euclidean inverse-chart normal metric block implies the literal
forward-adjoint chartGradientMap orthogonality at EVERY point of its true
target. Genuine derivative inverse identities come from the local diffeomorphism
germs, and the actual pullback matrix is identified with its derivative Gram.
No whole-face property is inferred from a fixed-centre assertion.
Codex AI; attributed physical normal-coordinate and
Mathlib local inverse, adjoint and finite-matrix proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff Topology InnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem actual_chart_gradient_normal_orthogonal_of_euclidean_inverse_normal_metric
    {n : ℕ} [NeZero n]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiffOn ℝ 1 (fun x => E x) E.source)
    (hEi : ContDiffOn ℝ 1 (fun y => E.symm y) E.target)
    (k : Fin n)
    (hBlock : CalderonPatch.HasNormalMetricBlock k
      (CalderonN.pullbackMetric (fun _ => (1 : CalderonN.Mat n)) (fun y => E.symm y)) E.target) :
    ∀ y ∈ E.target,∀ i : Fin n,i ≠ k →
      ⟪chartGradientMap E y (EuclideanSpace.single i 1),
        chartGradientMap E y (EuclideanSpace.single k 1)⟫_ℝ = 0 := by
  intro y hy i hik
  let H := fderiv ℝ (fun z => E.symm z) y
  let F := fderiv ℝ (fun z => E z) (E.symm y)
  have hHAt : DifferentiableAt ℝ (fun z => E.symm z) y :=
    (hEi.contDiffAt (E.open_target.mem_nhds hy)).differentiableAt_one
  have hyS : E.symm y ∈ E.source := E.map_target hy
  have hFAt : DifferentiableAt ℝ (fun z => E z) (E.symm y) :=
    (hE.contDiffAt (E.open_source.mem_nhds hyS)).differentiableAt_one
  have hFHMap : F.comp H = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hh : HasFDerivAt (fun z => E (E.symm z)) (F.comp H) y :=
      hFAt.hasFDerivAt.comp y hHAt.hasFDerivAt
    have he : id =ᶠ[nhds y] (fun z => E (E.symm z)) :=
      Filter.eventually_of_mem (E.open_target.mem_nhds hy) (fun z hz => (E.right_inv hz).symm)
    exact (hh.congr_of_eventuallyEq he).unique (hasFDerivAt_id y)
  have hHFMap : H.comp F = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hHi : HasFDerivAt (fun z => E.symm z) H (E (E.symm y)) := by
      simpa only [E.right_inv hy] using hHAt.hasFDerivAt
    have hh : HasFDerivAt (fun z => E.symm (E z)) (H.comp F) (E.symm y) :=
      hHi.comp (E.symm y) hFAt.hasFDerivAt
    have he : id =ᶠ[nhds (E.symm y)] (fun z => E.symm (E z)) :=
      Filter.eventually_of_mem (E.open_source.mem_nhds hyS) (fun z hz => (E.left_inv hz).symm)
    exact (hh.congr_of_eventuallyEq he).unique (hasFDerivAt_id (E.symm y))
  have hFH (x) : F (H x) = x := by
    have hh := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T x) hFHMap
    exact hh
  have hHF (x) : H (F x) = x := by
    have hh := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T x) hHFMap
    exact hh
  have hGram (j) : ⟪H (EuclideanSpace.single k 1),H (EuclideanSpace.single j 1)⟫_ℝ =
      if k=j then 1 else 0 := by
    calc
      _ = CalderonN.pullbackMetric (fun _ => (1 : CalderonN.Mat n))
          (fun z => E.symm z) y k j := by
        change ⟪H (EuclideanSpace.single k 1),H (EuclideanSpace.single j 1)⟫_ℝ =
          ((CalderonN.coordinateMatrix H)ᵀ*(1 : CalderonN.Mat n)*CalderonN.coordinateMatrix H) k j
        rw [Matrix.mul_one]
        simp only [Matrix.mul_apply,Matrix.transpose_apply,CalderonN.coordinateMatrix_apply]
        simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,CalderonN.axis,mul_comm]
      _ = _ := hBlock y hy j
  change ⟪F.adjoint (EuclideanSpace.single i 1),F.adjoint (EuclideanSpace.single k 1)⟫_ℝ = 0
  exact actual_forward_adjoint_mixed_normal_orthogonal H F k hFH hHF hGram i hik

end WeightedCalderon.CriticalRegularity
