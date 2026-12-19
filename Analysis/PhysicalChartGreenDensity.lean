module
public import PhysicalChartLaplacianCovariance
public import PhysicalMatrixMetricForcing
public import C1SmoothMatrixFlux

/-! Literal physical Green densities under a true LOCAL chart. The
Jacobian determinant, metric volume and conductivity-to-metric factors
are retained. Invertibility follows from the actual smooth inverse;
actual Piola flux plus the real derivative chain rule transports the
energy, and genuine Laplacian covariance transports its source term.
No coordinate-energy, volume, native manifold or boundary-conormal
certificate is supplied. This pointwise result precedes actual integral
transport and the finite boundary-face expansion.
New Codex AI; pinned BSD-3-Clause OpenAICalderon
MetricPullback/LinearMetric (606ebcb3305a1780744151f8455e6ab81243e8fc)
and actual attributed physical/Mathlib calculus foundations are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology Matrix InnerProductSpace Gradient Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem coordinate_derivative_apply_eq_sum
    (v : Space n → ℝ) (x w : Space n) :
    (fderiv ℝ v x) w=∑ i : Fin n,CalderonN.coordDeriv i v x*w i := by
  conv_lhs => rw [←CalderonN.vector_eq_sum_axis w]
  simp only [map_sum,map_smul,smul_eq_mul,CalderonN.coordDeriv]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem metric_flux_pairing_pullback
    (g : CalderonN.MetricField n) (F : Space n → Space n) (u v : Space n → ℝ)
    (z : Space n) (hF : DifferentiableAt ℝ F z)
    (hu : DifferentiableAt ℝ u (F z)) (hv : DifferentiableAt ℝ v (F z))
    (hJ : (CalderonN.coordinateJacobian F z).det≠0) :
    (∑ i : Fin n,CalderonN.coordDeriv i (v ∘ F) z*
      CalderonN.divergenceFlux (CalderonN.pullbackMetric g F) (u ∘ F) z i)=
      |(CalderonN.coordinateJacobian F z).det| *
        ∑ i : Fin n,CalderonN.coordDeriv i v (F z)*CalderonN.divergenceFlux g u (F z) i := by
  let J := CalderonN.coordinateJacobian F z
  let Z := CalderonN.metricFluxVector g u (F z)
  let w : Space n := WithLp.toLp 2 (J⁻¹ *ᵥ (fun i => Z i))
  let Q := CalderonN.metricFluxVector (CalderonN.pullbackMetric g F) (u ∘ F) z
  have hDw : (fderiv ℝ F z) w=Z := by
    ext i
    have hc := congrFun (CalderonN.coordinateMatrix_mulVec (fderiv ℝ F z) w) i
    change (J *ᵥ (J⁻¹ *ᵥ (fun j => Z j))) i=((fderiv ℝ F z) w) i at hc
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),Matrix.one_mulVec] at hc
    exact hc.symm
  have hQ : Q=|J.det| • w := CalderonN.metricFluxVector_pullbackMetric hF hu hJ
  have hPush : (fderiv ℝ F z) Q=|J.det| • Z := by rw [hQ,map_smul,hDw]
  have hComp : fderiv ℝ (v ∘ F) z=(fderiv ℝ v (F z)).comp (fderiv ℝ F z) :=
    (hv.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  calc
    _ = (fderiv ℝ (v ∘ F) z) Q := (coordinate_derivative_apply_eq_sum (v ∘ F) z Q).symm
    _ = (fderiv ℝ v (F z)) ((fderiv ℝ F z) Q) := by rw [hComp];rfl
    _ = (fderiv ℝ v (F z)) (|J.det| • Z) := by rw [hPush]
    _ = |J.det| * (fderiv ℝ v (F z)) Z := by rw [map_smul,smul_eq_mul]
    _ = _ := congrArg (fun a : ℝ => |J.det| * a) (coordinate_derivative_apply_eq_sum v (F z) Z)

theorem classical_matrix_flux_eq_conductivity_metric_flux
    (hn : 2 < n) (A : CalderonN.MetricField n) (hA : CalderonN.SmoothMetric univ A)
    (u : Space n → ℝ) (x : Space n) :
    classicalSmoothMatrixFlux A u x=CalderonN.metricFluxVector (conductivityMetricField A) u x := by
  ext i
  change (∑ j : Fin n,A x i j*PDE.partialDeriv j u x)=
    ∑ j : Fin n,CalderonN.divergenceCoeff (conductivityMetricField A) x i j*CalderonN.coordDeriv j u x
  simp only [divergenceCoeff_conductivity hn A hA.2 (mem_univ x)]
  rfl

theorem physical_green_density_pullback_local_chart
    (hn : 2 < n) (A : CalderonN.MetricField n) (hA : CalderonN.SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (φ ψ : 𝓓((⊤ : TopologicalSpace.Opens (Space n)),ℝ))
    {z : Space n} (hz : z∈Ψ.source) :
    |(CalderonN.coordinateJacobian Ψ z).det| *
      (⟪classicalSmoothMatrixFlux A φ.toFun (Ψ z),gradient ψ.toFun (Ψ z)⟫_ℝ-
        ψ.toFun (Ψ z)*matrixBoundaryForcing A hA φ (Ψ z))=
      ψ.toFun (Ψ z)*(CalderonN.chartVolume (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) z*
        CalderonN.laplace (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) (φ.toFun ∘ Ψ) z)+
      ∑ i : Fin n,CalderonN.coordDeriv i (ψ.toFun ∘ Ψ) z*
        CalderonN.divergenceFlux (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) (φ.toFun ∘ Ψ) z i := by
  have hD : DifferentiableAt ℝ Ψ z :=
    (hΨ.contDiffAt (Ψ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hJ : (CalderonN.coordinateJacobian Ψ z).det≠0 :=
    CalderonN.coordinateJacobian_det_ne_zero (physical_chart_fderiv_bijective Ψ hΨ hΨi hz)
  have hPair := metric_flux_pairing_pullback (conductivityMetricField A) Ψ φ.toFun ψ.toFun z
    hD (φ.contDiff.differentiable (by simp) (Ψ z)) (ψ.contDiff.differentiable (by simp) (Ψ z)) hJ
  have hPhys : (∑ i : Fin n,CalderonN.coordDeriv i ψ.toFun (Ψ z)*
      CalderonN.divergenceFlux (conductivityMetricField A) φ.toFun (Ψ z) i)=
      ⟪classicalSmoothMatrixFlux A φ.toFun (Ψ z),gradient ψ.toFun (Ψ z)⟫_ℝ := by
    rw [real_inner_comm,inner_gradient_left,classical_matrix_flux_eq_conductivity_metric_flux hn A hA]
    exact (coordinate_derivative_apply_eq_sum ψ.toFun (Ψ z)
      (CalderonN.metricFluxVector (conductivityMetricField A) φ.toFun (Ψ z))).symm
  rw [hPhys] at hPair
  have hg := smoothMetric_conductivity A hA.1 hA.2
  have hRestrict : CalderonN.SmoothMetric Ψ.target (conductivityMetricField A) :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ x)⟩
  rw [physical_laplace_pullback_local_chart Ψ hΨ hΨi (conductivityMetricField A)
      hRestrict φ.toFun φ.contDiff.contDiffOn hz,
    CalderonN.chartVolume_pullbackMetric,matrixBoundaryForcing_eq_metric_negative_laplace hn A hA,
    hPair]
  ring

end WeightedCalderon.GreenSource
