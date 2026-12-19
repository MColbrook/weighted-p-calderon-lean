module
public import ActualMatrixInverseMetricDrift
public import PhysicalNormalMetricFluxFactorSmooth
/-! Exact original matrix conormal in the inverse-principal normal metric, in every dimension. The true physical covector normalization, absolute Jacobian and density quotient are retained. Codex AI; attributed pinned Piola and chart-normal calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩

def matrixNormalPhysicalFluxFactor
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (A : MetricField (m+1)) (z : Space (m+1)) : ℝ :=
  (chartVolume (matrixPrincipalMetric A) (E z))⁻¹ *
    normalMetricPhysicalFluxFactor E (matrixPrincipalMetric A) z

theorem actual_matrix_inverse_normal_chart_flux
    (D : SmoothBoundedDomain (m+1))
    (A : MetricField (m+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock (0:Fin (m+1))
      (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0)
    (u : Space (m+1) → ℝ) (hu : ContDiff ℝ ∞ u)
    (x : Space (m+1)) (hx : x∈E.target)
    (hxb : x∈frontier (D.carrier : Set (Space (m+1)))) :
    letI := D.geometricAtlas
    SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) (classicalSmoothMatrixFlux A u) x=
      -matrixNormalPhysicalFluxFactor E A (E.symm x)*
        coordDeriv (0:Fin (m+1)) (u ∘ E) (E.symm x) := by
  letI := D.geometricAtlas
  let g := matrixPrincipalMetric A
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
  have hRho : chartVolume g x ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr ((matrixPrincipalMetric_smooth A hA).2 x (mem_univ _)).det_pos)
  have hFlux : classicalSmoothMatrixFlux A u x=
      (chartVolume g x)⁻¹ • metricFluxVector g u x := by
    ext i
    change (∑ j : Fin (m+1),A x i j*PDE.partialDeriv j u x)=
      (chartVolume g x)⁻¹ * ∑ j : Fin (m+1),
        divergenceCoeff g x i j*coordDeriv j u x
    simp only [CalderonN.divergenceCoeff,g,matrixPrincipalMetric_inverse A hA x]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change A x i j*coordDeriv j u x=
      (chartVolume g x)⁻¹*(chartVolume g x*A x i j*coordDeriv j u x)
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ hRho,one_mul]
  rw [original_normalFlux_eq_chart E.symm hEi hE 0 hSideInv x hx hxb,
    actualChartNormalFlux_eq_covector,hFlux,map_smul]
  simp only [PiLp.smul_apply,smul_eq_mul,hComponent,
    matrixNormalPhysicalFluxFactor,normalMetricPhysicalFluxFactor,q,E.right_inv hx,g]
  ring

end WeightedCalderon.GreenSource
