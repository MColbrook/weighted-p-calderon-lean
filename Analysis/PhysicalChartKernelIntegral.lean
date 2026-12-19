module
public import PhysicalChartSurfaceIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! Literal two-variable physical surface kernel integrals in a real chart.
Actual product integrability is derived from compact physical test supports.
Both surface integrations are then transported by the exact area theorem.
No DN representation, area, integrability or kernel-smoothness certificate
is supplied. New assembly by Codex AI, reusing the
attributed PDEAtlas area formula and Mathlib compact integration/Fubini. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

theorem physical_chart_kernel_integral (i : Fin A.N)
    (K : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hK : Continuous K)
    (φ ψ : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ)
    (hsφ : tsupport φ ⊆ (A.chart i).source)
    (hsψ : tsupport ψ ⊆ (A.chart i).source) :
    Integrable (fun q => φ q.1 * (ψ q.2 * K q))
        ((surfaceMeasure Ω).prod (surfaceMeasure Ω)) ∧
      (∫ x,φ x * (∫ y,ψ y * K (x,y) ∂surfaceMeasure Ω) ∂surfaceMeasure Ω) =
        ∫ u in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
          ∫ v in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
            chartBoundaryJacobian (m := m) (Ω := Ω) i u *
              chartBoundaryJacobian (m := m) (Ω := Ω) i v *
              K (chartBoundaryParametrization (m := m) (Ω := Ω) i u,
                chartBoundaryParametrization (m := m) (Ω := Ω) i v) *
              ψ (chartBoundaryParametrization (m := m) (Ω := Ω) i v) *
              φ (chartBoundaryParametrization (m := m) (Ω := Ω) i u) := by
  letI : IsFiniteMeasure (surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω := Ω)⟩
  let jp := fun q : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) =>
    φ q.1 * (ψ q.2 * K q)
  have hjc : Continuous jp := (hφ.comp continuous_fst).mul
    ((hψ.comp continuous_snd).mul hK)
  have hjh : HasCompactSupport jp := by
    apply (hcφ.prod hcψ).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hcφ.isClosed.prod hcψ.isClosed)
    intro q hq
    constructor
    · by_contra hx
      exact hq (by simp [jp,image_eq_zero_of_notMem_tsupport hx])
    · by_contra hy
      exact hq (by simp [jp,image_eq_zero_of_notMem_tsupport hy])
  have hji : Integrable jp ((surfaceMeasure Ω).prod (surfaceMeasure Ω)) :=
    hjc.integrable_of_hasCompactSupport hjh
  have hm : AEStronglyMeasurable
      (fun x => φ x * (∫ y,ψ y * K (x,y) ∂surfaceMeasure Ω)) (surfaceMeasure Ω) := by
    simpa only [jp,integral_const_mul] using hji.integral_prod_left.aestronglyMeasurable
  have hinner (x : EuclideanSpace ℝ (Fin (m+1))) :
      (∫ y,ψ y * K (x,y) ∂surfaceMeasure Ω) =
        ∫ v in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
          chartBoundaryJacobian (m := m) (Ω := Ω) i v *
            (ψ (chartBoundaryParametrization (m := m) (Ω := Ω) i v) *
              K (x,chartBoundaryParametrization (m := m) (Ω := Ω) i v)) := by
    have hc : HasCompactSupport (fun y => ψ y * K (x,y)) := hcψ.mul_right
    have hs : tsupport (fun y => ψ y * K (x,y)) ⊆ (A.chart i).source :=
      tsupport_mul_subset_left.trans hsψ
    simpa only [smul_eq_mul] using
      (physical_chart_surface_integral_of_compact_support i (fun y => ψ y * K (x,y))
        (hψ.mul (hK.comp (continuous_const.prodMk continuous_id))) hc hs).2.2
  refine ⟨hji,?_⟩
  calc
    _ = ∫ x in (A.chart i).source,
        φ x * (∫ y,ψ y * K (x,y) ∂surfaceMeasure Ω) ∂surfaceMeasure Ω :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsφ h)),zero_mul])).symm
    _ = ∫ u in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
        chartBoundaryJacobian (m := m) (Ω := Ω) i u *
          (φ (chartBoundaryParametrization (m := m) (Ω := Ω) i u) *
            (∫ y,ψ y * K (chartBoundaryParametrization (m := m) (Ω := Ω) i u,y)
              ∂surfaceMeasure Ω)) := by
      simpa only [smul_eq_mul] using
        integral_surfaceMeasure_restrict_chartSource i _ hm.restrict
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [hinner]
      simp only [← mul_assoc]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with v
      ring

end WeightedCalderon.GreenSource
