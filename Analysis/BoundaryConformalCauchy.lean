module

public import NearIdentityConformal
public import ChartBoundaryCauchy

/-! Actual scalar boundary continuation for a conformal coordinate map.
The literal scalar Piola equations and the constructed smooth DJ_n segment
means are used on the original interior side; no elliptic equation for
the displacement is an input. An actual chart and actual boundary value
and full first-derivative matching imply identity on a physical interior
neighborhood. Deriving these boundary first derivatives from tangential
identity/conformality/side preservation, and deriving the background
Cauchy data from original nonlinear fluxes, are separate obligations.
This is a proof bridge for source Lemma 6.2, not its complete boundary
alternative. Author: Codex AI. The attributed
Piola, mean-tensor and scalar Cauchy proofs are reused unchanged. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem conformal_eqOn_id_near_chart_boundary_of_first_jet (hn : 2 < n)
    (Ω U : Set (Space n)) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hconf : ∀ x ∈ U ∩ Ω, ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n))
    (hdet : ∀ x ∈ U ∩ Ω, 0 < (CalderonN.coordinateJacobian F x).det)
    (hclose : ∀ x ∈ U, ∀ j : Fin n, ‖coordinateRow F j x - CalderonN.axis j‖ < 1 / 2)
    (hDir : EqOn F id (U ∩ frontier Ω))
    (hFirst : ∀ x ∈ U ∩ frontier Ω, fderiv ℝ F x = ContinuousLinearMap.id ℝ (Space n))
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hPi : e P i = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn F id (Metric.ball P r ∩ Ω) := by
  have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hInner : IsOpen (U ∩ Ω) := hU.inter hΩ
  have hzero (j : Fin n) : ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧
      EqOn (fun x ↦ F x j - x j) 0 (Metric.ball P r ∩ Ω) := by
    have hv := coordinateRow_contDiffOn U hU F hF j
    have hsegment (x : Space n) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        1 / 4 < ‖fluxSegment (CalderonN.axis j) (coordinateRow F j x) t‖ :=
      fluxSegment_norm_lower_of_unit_close _ _ (by simp [CalderonN.axis]) (hclose x hx j) t ht
    obtain ⟨M,hM,hSym,hPos,hIdentity⟩ := exists_smooth_positive_flux_mean
      U hU (n : ℝ) hp (1/4) (by norm_num) (CalderonN.axis j) (coordinateRow F j) hv hsegment
    let f : Space n → ℝ := fun x ↦ F x j - x j
    have hf : ContDiffOn ℝ ∞ f U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hF).sub
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
    have hDiv (x : Space n) (hx : x ∈ U ∩ Ω) :
        CalderonN.coordinateFluxDivergence (fun y ↦ M y (gradient f y)) x = 0 := by
      have heq : (fun y ↦ M y (gradient f y)) =ᶠ[𝓝 x]
          (fun y ↦ flux (n : ℝ) 1 (coordinateRow F j y) - flux (n : ℝ) 1 (CalderonN.axis j)) := by
        filter_upwards [hU.mem_nhds hx.1] with y hy
        have hd := (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
        dsimp only [f]
        rw [gradient_coordinate_displacement F y j hd]
        exact hIdentity y hy
      rw [CalderonN.coordinateFluxDivergence_congr_germ heq]
      simpa only [CalderonN.coordinateFluxDivergence,CalderonN.coordDeriv,
        PiLp.sub_apply,fderiv_sub_const] using
        (conformal_coordinate_flux_divergence_of_contDiffOn (U ∩ Ω) hInner F
          (hF.mono inter_subset_left) hconf hdet x hx j)
    let g := conductivityMetricField (fun x ↦ CalderonN.coordinateMatrix (M x))
    have hA := coordinateMatrixField_contDiffOn U M hM
    have hPosA (x : Space n) (hx : x ∈ U) :=
      coordinateMatrix_posDef_of_inner (M x) (hSym x hx) (hPos x hx)
    have hg : CalderonN.SmoothMetric U g := smoothMetric_conductivity _ hA hPosA
    have hH := (harmonic_of_smooth_positive_map_divergence hn (U ∩ Ω) hInner M
      (hM.mono inter_subset_left)
      (fun x hx ↦ hSym x hx.1) (fun x hx ↦ hPos x hx.1) f
      (hf.mono inter_subset_left) hDiv).2
    have hHu : EqOn (CalderonN.laplace g f) 0 (U ∩ Ω) := fun x hx ↦ hH.2 x hx
    have hHz : EqOn (CalderonN.laplace g (0 : Space n → ℝ)) 0 (U ∩ Ω) := by
      intro x hx
      have hz (k : Fin n) : CalderonN.coordDeriv k (0 : Space n → ℝ) = 0 := by
        funext y
        simp [CalderonN.coordDeriv]
      simp only [CalderonN.laplace,hz,Pi.zero_apply,mul_zero,sub_zero,Finset.sum_const_zero]
    have hDirf : EqOn f 0 (U ∩ frontier Ω) := by
      intro x hx
      change F x j - x j = 0
      rw [hDir hx]
      exact sub_self _
    have hDf (x : Space n) (hx : x ∈ U ∩ frontier Ω) : fderiv ℝ f x = 0 := by
      have hd := (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx.1)
      have hFj : HasFDerivAt (fun y ↦ F y j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ F x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℝ ((fun y ↦ F y j) - (EuclideanSpace.proj (𝕜 := ℝ) j : Space n → ℝ)) x = 0
      rw [(hFj.sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv,hFirst x hx]
      simp
    have hFlux : EqOn (chartConormalDensity g e.symm f i)
        (chartConormalDensity g e.symm (0 : Space n → ℝ) i)
        (CalderonPatch.boundaryFace (e.target ∩ e.symm ⁻¹' U) i) := by
      intro y hy
      have hx : e.symm y ∈ U ∩ frontier Ω :=
        ⟨hy.1.2,inverse_chart_face_mem_frontier Ω e i hside y ⟨hy.1.1,hy.2⟩⟩
      simp only [chartConormalDensity,CalderonN.divergenceFlux,CalderonN.coordDeriv,
        hDf (e.symm y) hx,zero_apply,mul_zero,Finset.sum_const_zero]
      simp
    exact eqOn_near_physical_boundary_of_chart_conormal Ω U hU g hg e he hei i hside
      f 0 hf contDiffOn_const hHu hHz hDirf hFlux P hPU hPe hPi
  choose r hr hBU hz using hzero
  let W : Set (Space n) := ⋂ j : Fin n, Metric.ball P (r j)
  have hW : IsOpen W := isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_ball
  have hPW : P ∈ W := mem_iInter.mpr fun j ↦ Metric.mem_ball_self (hr j)
  obtain ⟨t,ht,hBW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hPW)
  let j0 : Fin n := ⟨0,by omega⟩
  refine ⟨t,ht,fun x hx ↦ hBU j0 (mem_iInter.mp (hBW hx) j0),?_⟩
  intro x hx
  ext j
  exact sub_eq_zero.mp (hz j ⟨mem_iInter.mp (hBW hx.1) j,hx.2⟩)

end WeightedCalderon.ConductivityMetric
