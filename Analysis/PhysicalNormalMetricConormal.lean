module
public import SmoothTotalNormalMetricChart
public import SmoothMatrixDNConormalReadout
public import PhysicalMatrixMetricForcing

/-! Actual physical conductivity conormal in a genuine first-normal metric chart.
The coefficient contains BOTH the physical conormal normalization and the true
absolute chart Jacobian, with the exact pulled-back metric volume. The literal
matrix flux is identified with the true conductivity metric before Piola and
normal-block reduction. No flux/normal/density identity is a premise.
Codex AI; attributed actual chart normals/Piola,
conductivity metric and native inverse normal-row proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

def normalMetricPhysicalFluxFactor
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (g : MetricField (m+1)) (z : Space (m+1)) : ℝ :=
  ‖actualChartConormal E.symm (0:Fin (m+1)) (E z)‖⁻¹ *
    |(coordinateJacobian E z).det|⁻¹ * chartVolume (pullbackMetric g E) z

theorem classicalSmoothMatrixFlux_eq_conductivity_metricFlux
    (hn : 2 < m+1) (A : MetricField (m+1)) (hA : SmoothMetric univ A)
    (u : Space (m+1) → ℝ) :
    classicalSmoothMatrixFlux A u=metricFluxVector (conductivityMetricField A) u := by
  funext x
  ext i
  change (∑ j:Fin (m+1),A x i j*PDE.partialDeriv j u x)=
    ∑ j:Fin (m+1),divergenceCoeff (conductivityMetricField A) x i j*coordDeriv j u x
  apply Finset.sum_congr rfl
  intro j _
  rw [divergenceCoeff_conductivity hn A hA.2 (mem_univ x)]
  rfl

theorem actual_matrix_normal_chart_flux
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (A : MetricField (m+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock (0:Fin (m+1))
      (pullbackMetric (conductivityMetricField A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0)
    (u : Space (m+1) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x : Space (m+1)) (hx : x∈E.target)
    (hxb : x∈frontier (D.carrier : Set (Space (m+1)))) :
    letI := D.geometricAtlas
    SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) (classicalSmoothMatrixFlux A u) x=
      -normalMetricPhysicalFluxFactor E (conductivityMetricField A) (E.symm x)*
        coordDeriv (0:Fin (m+1)) (u ∘ E) (E.symm x) := by
  letI := D.geometricAtlas
  let g := conductivityMetricField A
  let q := E.symm x
  have hq : q∈E.source := E.map_target hx
  have hJ : (coordinateJacobian E q).det≠0 := by
    simpa only [OpenPartialHomeomorph.symm_symm] using
      openPartial_inverse_coordinateJacobian_det_ne_zero E.symm hEi hE q hq
  have hAbs : |(coordinateJacobian E q).det|≠0 := abs_ne_zero.mpr hJ
  have hPull := divergenceFlux_pullback_eq_chartConormal g E u (0:Fin (m+1)) q
    (hE.differentiable (by simp) q) (hu.differentiable (by simp) (E q)) hJ
  have hDensity := chartConormalDensity_eq_actual_normal E.symm hEi hE g u
    (0:Fin (m+1)) x hx
  have hCov : divergenceFlux (pullbackMetric g E) (u ∘ E) q 0=
      |(coordinateJacobian E q).det| *(fderiv ℝ E.symm x (metricFluxVector g u x)) 0 := by
    simpa only [OpenPartialHomeomorph.symm_symm,q] using hPull.trans hDensity
  have hRow (j : Fin (m+1)) : (pullbackMetric g E q)⁻¹ 0 j=
      if (0:Fin (m+1))=j then 1 else 0 :=
    inverse_normalMetricBlock_row hN hq (hG.2 _ hq) j
  have hNormal : divergenceFlux (pullbackMetric g E) (u ∘ E) q 0=
      chartVolume (pullbackMetric g E) q*coordDeriv 0 (u ∘ E) q := by
    simp only [divergenceFlux,CalderonN.divergenceCoeff,
      hRow,mul_ite,mul_one,mul_zero,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hComponent : (fderiv ℝ E.symm x (metricFluxVector g u x)) 0=
      |(coordinateJacobian E q).det|⁻¹*
        (chartVolume (pullbackMetric g E) q*coordDeriv 0 (u ∘ E) q) := by
    rw [←hNormal,hCov,←mul_assoc,inv_mul_cancel₀ hAbs,one_mul]
  have hSideInv : ∀ y∈E.symm.source,
      y∈(D.carrier : Set (Space (m+1))) ↔ 0<E.symm y 0 := by
    intro y hy
    simpa only [E.right_inv hy] using hSide (E.symm y) (E.map_target hy)
  rw [classicalSmoothMatrixFlux_eq_conductivity_metricFlux hn A hA,
    original_normalFlux_eq_chart E.symm hEi hE 0 hSideInv x hx hxb,
    actualChartNormalFlux_eq_covector,hComponent]
  change -‖actualChartConormal E.symm 0 x‖⁻¹*
      (|(coordinateJacobian E q).det|⁻¹*(chartVolume (pullbackMetric g E) q*
        coordDeriv 0 (u ∘ E) q))=_
  simp only [normalMetricPhysicalFluxFactor,q,E.right_inv hx]
  ring

end WeightedCalderon.GreenSource
