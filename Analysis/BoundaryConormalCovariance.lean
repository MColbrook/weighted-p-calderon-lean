module

public import BoundaryChartPiola
public import ChartConormalDensity

/-! Actual conormal covariance under a genuine boundary-fixing local map.
The true chart derivative is the boundary normal covector. The proved
rank-one determinant/Piola row identity eliminates the map's absolute
Jacobian, retaining the actual common flattening-chart density. No
conormal-covariance, first-jet or orientation conclusion is an input.
Author: Codex AI. Reuses the attributed actual
OpenAICalderon metric-flux transformation and pinned matrix identities. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem chartConormalDensity_eq_actual_normal
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (g : CalderonN.MetricField n) (u : Space n → ℝ) (i : Fin n)
    (x : Space n) (hx : x ∈ e.source) :
    chartConormalDensity g e.symm u i (e x) =
      |(CalderonN.coordinateJacobian e.symm (e x)).det| *
        (fderiv ℝ e x (CalderonN.metricFluxVector g u x)) i := by
  let J := CalderonN.coordinateJacobian e.symm (e x)
  let A := CalderonN.coordinateJacobian e x
  have hJ : J.det ≠ 0 :=
    openPartial_inverse_coordinateJacobian_det_ne_zero e he hei (e x) (e.map_source hx)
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
    (CalderonN.coordinateMatrix_mulVec (fderiv ℝ e x) (CalderonN.metricFluxVector g u x)) i
  change (A *ᵥ (fun j ↦ CalderonN.divergenceFlux g u x j)) i = _ at hVector
  unfold chartConormalDensity
  rw [e.left_inv hx]
  change |J.det| * (J⁻¹ *ᵥ (fun j ↦ CalderonN.divergenceFlux g u x j)) i = _
  rw [← hInv,hVector]

 theorem actual_boundary_normal_metric_flux_invariant
    (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω)
    (hdet : (CalderonN.coordinateJacobian F P).det ≠ 0)
    (g : CalderonN.MetricField n) (u : Space n → ℝ) (hu : DifferentiableAt ℝ u P) :
    (fderiv ℝ e P (CalderonN.metricFluxVector (CalderonN.pullbackMetric g F) (u ∘ F) P)) i =
      (fderiv ℝ e P (CalderonN.metricFluxVector g u P)) i := by
  have hFP : F P = P := hfix ⟨hPU,hP⟩
  have hFd : DifferentiableAt ℝ F P :=
    (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hPU)
  have huf : DifferentiableAt ℝ u (F P) := by simpa only [hFP] using hu
  have hFlux := CalderonN.metricFluxVector_pullbackMetric (g := g) hFd huf hdet
  let J := CalderonN.coordinateJacobian F P
  let V := CalderonN.metricFluxVector g u (F P)
  let w : Space n := WithLp.toLp 2 (J⁻¹ *ᵥ (fun j ↦ V j))
  have hDw : fderiv ℝ F P w = V := by
    ext j
    have hh := congrFun (CalderonN.coordinateMatrix_mulVec (fderiv ℝ F P) w) j
    change (J *ᵥ (J⁻¹ *ᵥ (fun k ↦ V k))) j = (fderiv ℝ F P w) j at hh
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec] at hh
    exact hh.symm
  have hrow := (actual_chart_boundary_piola Ω U hU e he hei i hside F hF hfix hmap
    P hPU hPe hP hdet).2 w
  rw [hDw] at hrow
  have hFlux' : CalderonN.metricFluxVector (CalderonN.pullbackMetric g F) (u ∘ F) P =
      |J.det| • w := hFlux
  rw [hFlux',map_smul,PiLp.smul_apply,smul_eq_mul]
  rw [← hrow]
  simp only [V,hFP]

 theorem actual_boundary_chart_conormal_invariant
    (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source) (hP : P ∈ frontier Ω)
    (hdet : (CalderonN.coordinateJacobian F P).det ≠ 0)
    (g : CalderonN.MetricField n) (u : Space n → ℝ) (hu : DifferentiableAt ℝ u P) :
    chartConormalDensity (CalderonN.pullbackMetric g F) e.symm (u ∘ F) i (e P) =
      chartConormalDensity g e.symm u i (e P) := by
  rw [chartConormalDensity_eq_actual_normal e he hei _ _ i P hPe,
    chartConormalDensity_eq_actual_normal e he hei _ _ i P hPe]
  exact congrArg (fun t : ℝ ↦ |(CalderonN.coordinateJacobian e.symm (e P)).det| * t)
    (actual_boundary_normal_metric_flux_invariant Ω U hU e he hei i hside F hF hfix hmap
      P hPU hPe hP hdet g u hu)

end WeightedCalderon.ConductivityMetric
