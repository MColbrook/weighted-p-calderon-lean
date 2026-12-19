module

public import BoundaryConormalCovariance
public import LinearizedConormal

/-! True original outward unit-normal flux in a genuine flattening chart.
The conormal is the Riesz representative of the actual chart-height
derivative, and its negative normalization has unit length and points
outward. Equal nonlinear normal fluxes imply equal actual chart conormal
densities, with the full absolute Jacobian retained. The normal is
constructed; no flux-to-conormal certificate is a hypothesis.
Author: Codex AI. The Riesz normalization proof is
adapted from PDEAtlas Boundary.Trace.C1.Normal (Apache-2.0, pinned commit
5667695a5658fd715b2b0066e961f33fe056b258) to an arbitrary actual smooth
partial chart; no imported statement is weakened. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def actualChartConormal (e : OpenPartialHomeomorph (Space n) (Space n))
    (i : Fin n) (x : Space n) : Space n :=
  (InnerProductSpace.toDual ℝ (Space n)).symm
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ e x))

 def actualChartOutwardUnitNormal (e : OpenPartialHomeomorph (Space n) (Space n))
    (i : Fin n) (x : Space n) : Space n :=
  -(‖actualChartConormal e i x‖)⁻¹ • actualChartConormal e i x

 theorem actualChartConormal_ne_zero
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (i : Fin n) (x : Space n) (hx : x ∈ e.source) : actualChartConormal e i x ≠ 0 := by
  let L : Space n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ e x)
  let w := fderiv ℝ e.symm (e x) (CalderonN.axis i)
  have hProd := openPartial_fderiv_inverse_product e.symm hei he (e x) (e.map_source hx)
  rw [e.left_inv hx] at hProd
  have hw : L w = 1 := by
    have hh := congrArg (fun A : Space n →L[ℝ] Space n ↦ A (CalderonN.axis i)) hProd
    have hc := congrArg (fun z : Space n ↦ z i) hh
    simpa [L,w,CalderonN.axis] using hc
  intro hzero
  have hd := congrArg (InnerProductSpace.toDual ℝ (Space n)) hzero
  have hL : L = 0 := by simpa only [actualChartConormal,LinearIsometryEquiv.apply_symm_apply,map_zero,L] using hd
  rw [hL] at hw
  norm_num at hw

 theorem norm_actualChartOutwardUnitNormal
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (i : Fin n) (x : Space n) (hx : x ∈ e.source) :
    ‖actualChartOutwardUnitNormal e i x‖ = 1 := by
  have hc := actualChartConormal_ne_zero e he hei i x hx
  simp only [actualChartOutwardUnitNormal,norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,
    abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

 theorem actualChartNormalFlux_eq_covector
    (e : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n) (x v : Space n) :
    ⟪v,actualChartOutwardUnitNormal e i x⟫_ℝ =
      -‖actualChartConormal e i x‖⁻¹ * (fderiv ℝ e x v) i := by
  have hdual : (InnerProductSpace.toDual ℝ (Space n)) (actualChartConormal e i x) =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ e x) :=
    (InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply _
  have hi := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L v) hdual
  change ⟪actualChartConormal e i x,v⟫_ℝ = (fderiv ℝ e x v) i at hi
  have hs : ⟪v,actualChartConormal e i x⟫_ℝ = ⟪actualChartConormal e i x,v⟫_ℝ := real_inner_comm _ _
  rw [actualChartOutwardUnitNormal,real_inner_smul_right,hs,hi]

 theorem actualChartOutwardUnitNormal_orthogonal_tangent
    (e : OpenPartialHomeomorph (Space n) (Space n)) (i : Fin n) (x v : Space n)
    (hv : (fderiv ℝ e x v) i = 0) :
    ⟪v,actualChartOutwardUnitNormal e i x⟫_ℝ = 0 := by
  rw [actualChartNormalFlux_eq_covector,hv,mul_zero]

 theorem actualChartNormalFlux_eq_iff
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (i : Fin n) (x : Space n) (hx : x ∈ e.source) (v w : Space n) :
    ⟪v,actualChartOutwardUnitNormal e i x⟫_ℝ = ⟪w,actualChartOutwardUnitNormal e i x⟫_ℝ ↔
      (fderiv ℝ e x v) i = (fderiv ℝ e x w) i := by
  rw [actualChartNormalFlux_eq_covector,actualChartNormalFlux_eq_covector]
  have hc : -‖actualChartConormal e i x‖⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero
    (norm_ne_zero_iff.mpr (actualChartConormal_ne_zero e he hei i x hx)))
  constructor
  · exact mul_left_cancel₀ hc
  · exact congrArg (fun t : ℝ ↦ -‖actualChartConormal e i x‖⁻¹ * t)

 theorem chartConormal_apply_outward_neg
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (i : Fin n) (x : Space n) (hx : x ∈ e.source) :
    (fderiv ℝ e x (actualChartOutwardUnitNormal e i x)) i = -‖actualChartConormal e i x‖ := by
  have hc := actualChartConormal_ne_zero e he hei i x hx
  have hdual : (InnerProductSpace.toDual ℝ (Space n)) (actualChartConormal e i x) =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ e x) :=
    (InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply _
  have hi := congrArg (fun L : Space n →L[ℝ] ℝ ↦ L (actualChartConormal e i x)) hdual
  change ⟪actualChartConormal e i x,actualChartConormal e i x⟫_ℝ =
    (fderiv ℝ e x (actualChartConormal e i x)) i at hi
  rw [real_inner_self_eq_norm_mul_norm] at hi
  rw [actualChartOutwardUnitNormal,map_smul,PiLp.smul_apply,smul_eq_mul,← hi]
  field_simp [norm_ne_zero_iff.mpr hc]

 theorem nonlinearChartDensity_eq_actual_covector
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (p : ℝ) (γ u : Space n → ℝ) (i : Fin n) (x : Space n) (hx : x ∈ e.source) :
    nonlinearChartConormalDensity p γ u e.symm i (e x) =
      |(CalderonN.coordinateJacobian e.symm (e x)).det| *
        (fderiv ℝ e x (flux p (γ x) (gradient u x))) i := by
  let J := CalderonN.coordinateJacobian e.symm (e x)
  let A := CalderonN.coordinateJacobian e x
  have hJ : J.det ≠ 0 := openPartial_inverse_coordinateJacobian_det_ne_zero e he hei (e x) (e.map_source hx)
  have hProd : A * J = 1 := by
    have hh := openPartial_fderiv_inverse_product e.symm hei he (e x) (e.map_source hx)
    rw [e.left_inv hx,OpenPartialHomeomorph.symm_symm] at hh
    have hm := congrArg CalderonN.coordinateMatrix hh
    simpa only [CalderonN.coordinateMatrix_comp,CalderonN.coordinateMatrix_id,
      CalderonN.coordinateJacobian,A,J] using hm
  have hInv : A = J⁻¹ := by
    calc
      A = A * (J * J⁻¹) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),mul_one]
      _ = (A * J) * J⁻¹ := by rw [Matrix.mul_assoc]
      _ = J⁻¹ := by rw [hProd,one_mul]
  have hVector := congrFun
    (CalderonN.coordinateMatrix_mulVec (fderiv ℝ e x) (flux p (γ x) (gradient u x))) i
  change (A *ᵥ (fun j ↦ flux p (γ x) (gradient u x) j)) i = _ at hVector
  unfold nonlinearChartConormalDensity
  rw [e.left_inv hx]
  change |J.det| * (J⁻¹ *ᵥ (fun j ↦ flux p (γ x) (gradient u x) j)) i = _
  rw [← hInv,hVector]

 theorem nonlinear_chart_density_eq_of_actual_normal_flux
    (Ω U : Set (Space n))
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (p : ℝ) (γs γt us ut : Space n → ℝ)
    (hFlux : EqOn (fun x ↦ ⟪flux p (γs x) (gradient us x),actualChartOutwardUnitNormal e i x⟫_ℝ)
      (fun x ↦ ⟪flux p (γt x) (gradient ut x),actualChartOutwardUnitNormal e i x⟫_ℝ)
        (U ∩ e.source ∩ frontier Ω)) :
    EqOn (nonlinearChartConormalDensity p γs us e.symm i)
      (nonlinearChartConormalDensity p γt ut e.symm i)
        (CalderonPatch.boundaryFace (e.target ∩ e.symm ⁻¹' U) i) := by
  intro y hy
  let x := e.symm y
  have hxe : x ∈ e.source := e.map_target hy.1.1
  have hxF : x ∈ frontier Ω := inverse_chart_face_mem_frontier Ω e i hside y ⟨hy.1.1,hy.2⟩
  have hn := (actualChartNormalFlux_eq_iff e he hei i x hxe _ _).mp (hFlux ⟨⟨hy.1.2,hxe⟩,hxF⟩)
  have hEx : e x = y := e.right_inv hy.1.1
  have h1 := nonlinearChartDensity_eq_actual_covector e he hei p γs us i x hxe
  have h2 := nonlinearChartDensity_eq_actual_covector e he hei p γt ut i x hxe
  rw [hEx] at h1 h2
  exact h1.trans ((congrArg (fun t : ℝ ↦ |(CalderonN.coordinateJacobian e.symm y).det| * t) hn).trans h2.symm)

end WeightedCalderon.ConductivityMetric
