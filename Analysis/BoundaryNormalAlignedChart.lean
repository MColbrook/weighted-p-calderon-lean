module

public import BoundaryNormalAlignment
public import PDE.Elliptic.Regularity.Boundary.ChartCoefficientRegularity

/-! Actual normal-aligned chart, with no supplied nondegeneracy certificate.
The true C1 inverse identity gives an actual left inverse of the cotangent
derivative, so its normal covector cannot vanish. The constructed linear
shear is composed with the REAL partial homeomorphism. Its source, fixed
boundary-face values, actual Frechet derivative and both smoothness
directions are proved. Actual new cotangent rows are then orthogonal at
the selected source point. Numerical common-neighborhood/compact-family
bounds remain separate; arbitrary atlas coordinates are not assumed aligned.

Attribution: the short inverse-derivative argument is the literal pinned
PDEAtlas Team Apache-2.0 ChartCoefficientRegularity private proof, exposed
under a project name for reuse (commit 5667695a5658fd715b2b0066e961f33fe056b258).
Remaining shear/chart assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

theorem actual_chart_fderiv_comp_inverse_eq_id {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y∈E.target) :
    (fderiv ℝ (fun z => E z) (E.symm y)).comp
      (fderiv ℝ (fun z => E.symm z) y)=ContinuousLinearMap.id ℝ _ := by
  have hround : id=ᶠ[𝓝 y] fun z => E (E.symm z) :=
    Filter.eventually_of_mem (E.open_target.mem_nhds hy) fun z hz => (E.right_inv hz).symm
  exact ((((hE.differentiable (by norm_num) _).hasFDerivAt).comp y
    (hEi.differentiable (by norm_num) y).hasFDerivAt).congr_of_eventuallyEq hround).unique
      (hasFDerivAt_id y)

theorem actual_chart_cotangent_normal_ne_zero {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (x : EuclideanSpace ℝ (Fin n)) (hx : x∈E.source) (k : Fin n) :
    (fderiv ℝ (fun z => E z) x).adjoint (EuclideanSpace.single k 1)≠0 := by
  have hinv := actual_chart_fderiv_comp_inverse_eq_id E hE hEi (E.mapsTo hx)
  rw [E.left_inv hx] at hinv
  have hv :
      (fderiv ℝ (fun z => E.symm z) (E x)).adjoint
        ((fderiv ℝ (fun z => E z) x).adjoint (EuclideanSpace.single k 1))=
          EuclideanSpace.single k 1 := by
    simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n) =>
        L.adjoint (EuclideanSpace.single k 1)) hinv
  intro hz
  rw [hz,map_zero] at hv
  have hh := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z k) hv
  simpa [EuclideanSpace.single,PiLp.single_apply] using hh

def boundaryNormalAlignedChart {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  E.trans ((boundaryNormalShearEquiv
    (normalAligningTangent (fderiv ℝ (fun z => E z) x).adjoint k) k
      (normalAligningTangent_normal_coordinate _ k)).toHomeomorph.toOpenPartialHomeomorph)

theorem boundaryNormalAlignedChart_apply {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    boundaryNormalAlignedChart E x k y=
      boundaryNormalShear (normalAligningTangent (fderiv ℝ (fun z => E z) x).adjoint k) k
        (E y) := rfl

theorem boundaryNormalAlignedChart_source {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (boundaryNormalAlignedChart E x k).source=E.source := by
  change E.source∩E ⁻¹' univ=E.source
  simp only [preimage_univ,inter_univ]

theorem boundaryNormalAlignedChart_normal_coordinate {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    boundaryNormalAlignedChart E x k y k=E y k := by
  rw [boundaryNormalAlignedChart_apply]
  exact boundaryNormalShear_normal_coordinate _ _ k
    (normalAligningTangent_normal_coordinate _ k)

theorem boundaryNormalAlignedChart_boundary_value {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) (hy : E y k=0) :
    boundaryNormalAlignedChart E x k y=E y := by
  rw [boundaryNormalAlignedChart_apply,boundaryNormalShear_apply,hy,zero_smul,sub_zero]

theorem contDiff_infty_boundaryNormalAlignedChart {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun z => E z))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ContDiff ℝ ∞ (fun z => boundaryNormalAlignedChart E x k z) := by
  change ContDiff ℝ ∞ (fun z => boundaryNormalShear
    (normalAligningTangent (fderiv ℝ (fun w => E w) x).adjoint k) k (E z))
  exact (boundaryNormalShear
    (normalAligningTangent (fderiv ℝ (fun w => E w) x).adjoint k) k).contDiff.comp hE

theorem contDiff_infty_boundaryNormalAlignedChart_symm {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hEi : ContDiff ℝ ∞ (fun z => E.symm z))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ContDiff ℝ ∞ (fun z => (boundaryNormalAlignedChart E x k).symm z) := by
  change ContDiff ℝ ∞ (fun z => E.symm (boundaryNormalShear
    (-(normalAligningTangent (fderiv ℝ (fun w => E w) x).adjoint k)) k z))
  exact hEi.comp (boundaryNormalShear
    (-(normalAligningTangent (fderiv ℝ (fun w => E w) x).adjoint k)) k).contDiff

theorem fderiv_boundaryNormalAlignedChart {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (hE : DifferentiableAt ℝ (fun z => E z) y) :
    fderiv ℝ (fun z => boundaryNormalAlignedChart E x k z) y=
      (boundaryNormalShear
        (normalAligningTangent (fderiv ℝ (fun z => E z) x).adjoint k) k).comp
          (fderiv ℝ (fun z => E z) y) := by
  let A := boundaryNormalShear
    (normalAligningTangent (fderiv ℝ (fun z => E z) x).adjoint k) k
  have hh := A.hasFDerivAt.comp y hE.hasFDerivAt
  change HasFDerivAt (fun z => boundaryNormalAlignedChart E x k z)
    (A.comp (fderiv ℝ (fun z => E z) y)) y at hh
  exact hh.fderiv

theorem boundaryNormalAlignedChart_tangent_normal_inner_zero {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun z => E z)) (hEi : ContDiff ℝ 1 (fun z => E.symm z))
    (x : EuclideanSpace ℝ (Fin n)) (hx : x∈E.source) (k i : Fin n) (hi : i≠k) :
    ⟪(fderiv ℝ (fun z => boundaryNormalAlignedChart E x k z) x).adjoint
        (EuclideanSpace.single i 1),
      (fderiv ℝ (fun z => boundaryNormalAlignedChart E x k z) x).adjoint
        (EuclideanSpace.single k 1)⟫_ℝ=0 := by
  rw [fderiv_boundaryNormalAlignedChart E x x k (hE.differentiable (by norm_num) x),
    ContinuousLinearMap.adjoint_comp]
  exact normalAligningShear_tangent_normal_inner_zero _ k i hi
    (actual_chart_cotangent_normal_ne_zero E hE hEi x hx k)

end WeightedCalderon.CriticalRegularity
