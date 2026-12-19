module
public import PhysicalChartGreenDensity
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Actual Lebesgue transport of the PHYSICAL Green pairing to a true
local normal chart. The signed inward-side relation identifies the image
of the positive source. The actual compact second trial cancels the
physical integrand off the chart target. Mathlib change of variables
uses the real derivative and its actual injectivity, with the coordinate
determinant convention proved equal. No source-volume, chart integral,
boundary regularity or Green-pairing certificate is assumed.
New Codex AI; attributed Mathlib Jacobian integral,
OpenAICalderon coordinate determinant/Piola and preceding actual physical
conductivity/weak calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology InnerProductSpace Gradient Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem physical_green_integral_in_local_normal_chart
    (D : SmoothBoundedDomain n) (hn : 2 < n)
    (A : CalderonN.MetricField n) (hA : CalderonN.SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space n)) ↔ 0 < z 0)
    (φ ψ : 𝓓((⊤ : Opens (Space n)),ℝ)) (hψ : tsupport ψ.toFun ⊆ Ψ.target) :
    (∫ x in (D.carrier : Set (Space n)),
      ⟪classicalSmoothMatrixFlux A φ.toFun x,gradient ψ.toFun x⟫_ℝ-
        ψ.toFun x*matrixBoundaryForcing A hA φ x)=
      ∫ z in Ψ.source ∩ {z : Space n | 0 < z 0},
        ψ.toFun (Ψ z)*(CalderonN.chartVolume (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) z*
          CalderonN.laplace (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) (φ.toFun ∘ Ψ) z)+
        ∑ i : Fin n,CalderonN.coordDeriv i (ψ.toFun ∘ Ψ) z*
          CalderonN.divergenceFlux (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) (φ.toFun ∘ Ψ) z i := by
  let S := Ψ.source ∩ {z : Space n | 0 < z 0}
  let P : Space n → ℝ := fun x =>
    ⟪classicalSmoothMatrixFlux A φ.toFun x,gradient ψ.toFun x⟫_ℝ-
      ψ.toFun x*matrixBoundaryForcing A hA φ x
  have hS : MeasurableSet S :=
    (Ψ.open_source.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous)).measurableSet
  have hImage : Ψ '' S=(D.carrier : Set (Space n)) ∩ Ψ.target := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,hz0⟩,rfl⟩
      exact ⟨(hside z hz).mpr hz0,Ψ.map_source hz⟩
    · rintro ⟨hx,hxT⟩
      refine ⟨Ψ.symm x,⟨Ψ.map_target hxT,?_⟩,Ψ.right_inv hxT⟩
      apply (hside (Ψ.symm x) (Ψ.map_target hxT)).mp
      rwa [Ψ.right_inv hxT]
  have hDiff (z : Space n) (hz : z∈S) : DifferentiableAt ℝ Ψ z :=
    (hΨ.contDiffAt (Ψ.open_source.mem_nhds hz.1)).differentiableAt (by simp)
  have hChange := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun z hz => (hDiff z hz).hasFDerivAt.hasFDerivWithinAt)
    (Ψ.injOn.mono (inter_subset_left : S ⊆ Ψ.source)) P
  rw [hImage] at hChange
  have hZero (x : Space n) (hx : x∉Ψ.target) : P x=0 := by
    have hnot : x∉tsupport ψ.toFun := fun h => hx (hψ h)
    have hz : ψ.toFun x=0 := image_eq_zero_of_notMem_tsupport hnot
    have hd : gradient ψ.toFun x=0 := by
      rw [gradient,fderiv_of_notMem_tsupport ℝ hnot,map_zero]
    simp only [P,hz,hd,inner_zero_right,zero_mul,sub_zero]
  have hRestrict : (∫ x in (D.carrier : Set (Space n)),P x)=
      ∫ x in (D.carrier : Set (Space n)) ∩ Ψ.target,P x := by
    have h := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (D.carrier : Set (Space n))) hZero
    rw [Measure.restrict_restrict Ψ.open_target.measurableSet,inter_comm] at h
    exact h.symm
  calc
    _ = ∫ x in (D.carrier : Set (Space n)) ∩ Ψ.target,P x := hRestrict
    _ = ∫ z in S,|LinearMap.det (fderiv ℝ Ψ z).toLinearMap| • P (Ψ z) := hChange
    _ = _ := by
      apply setIntegral_congr_fun hS
      intro z hz
      simpa only [smul_eq_mul,CalderonN.coordinateJacobian,CalderonN.coordinateMatrix_det_eq,P] using
        physical_green_density_pullback_local_chart hn A hA Ψ hΨ hΨi φ ψ hz.1

end WeightedCalderon.GreenSource
