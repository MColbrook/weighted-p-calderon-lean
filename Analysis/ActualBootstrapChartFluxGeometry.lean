module
public import OriginalNoncriticalChartBootstrapState
public import ActualNormalScalarFluxDerivative
public import ActualClassicalChartGradientIdentity
/-! Actual scalar normal implicit hypotheses and state positivity on the ENTIRE
retained compact cutoff core. The physical original gradient is reconstructed
by the genuine inverse-chart chain rule; original noncritical p-flux agreement
then supplies the actual positive-definite matrix and nonzero scalar derivative.
No coordinate-gradient or normal-invertibility certificate is assumed.
Attributed project real chart/p-flux/coordinate proofs reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem actual_bootstrap_chart_normal_flux_geometry_on_core
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F) (hf0 : ContDiff ℝ ∞ f0)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ) (hw : w=(fun y => s.η.toFun y*
      (F ((s.atlas.chart s.index).symm y)-f0 ((s.atlas.chart s.index).symm y))))
    (y : X) (hy : y ∈ s.K) :
    ContDiffAt ℝ ∞ (fun q => actualCenteredChartFlux (s.atlas.chart s.index)
      s.J (gradient f0) q (Fin.last m)) (y,gradient w y) ∧
    Matrix.PosDef (fun i j => fderiv ℝ
      (actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0))
        (y,gradient w y) (0,EuclideanSpace.single j 1) i) ∧
    fderiv ℝ (fun q => actualCenteredChartFlux (s.atlas.chart s.index)
      s.J (gradient f0) q (Fin.last m)) (y,gradient w y)
        (0,EuclideanSpace.single (Fin.last m) 1) ≠ 0 := by
  let E := s.atlas.chart s.index
  let B := actualCenteredChartFlux E s.J (gradient f0)
  have hyχ : y ∈ tsupport s.χ.toFun := by
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset hy)]
    exact one_ne_zero
  have hyT : y ∈ E.target := s.inner_support hyχ
  have hReconstruct : chartGradientMap E y (gradient w y)+gradient f0 (E.symm y)
      =gradient F (E.symm y) := by
    rw [hw]
    exact actual_classical_shifted_chart_gradient_on_cutoff_core E
      (s.chart_smooth.of_le (by simp)) (s.inverse_smooth.of_le (by simp))
      F f0 hF (hf0.of_le (by simp)) s.η.toFun y hyT (s.actual_core y hyχ)
  have hRange := s.original_noncritical_range (E.symm y) (E.map_target hyT)
  have hNoncritical : chartGradientMap E y (gradient w y)+gradient f0 (E.symm y) ≠ 0 := by
    rw [hReconstruct]
    exact hRange.1
  have hDerivative : fderiv ℝ s.J (chartGradientMap E y (gradient w y)+gradient f0 (E.symm y)) =
      fluxDerivative p 1 (chartGradientMap E y (gradient w y)+gradient f0 (E.symm y)) := by
    rw [hReconstruct]
    exact hRange.2
  have hdGrad : ContDiff ℝ ∞ (gradient f0) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hf0.fderiv_right (m := ∞) (by simp))
  have hA := actual_centered_chart_state_matrix_posDef_on_pflux_range E
    s.chart_smooth s.inverse_smooth s.J (gradient f0) s.flux_smooth hdGrad
      p hp y (gradient w y) hyT hNoncritical hDerivative
  have hB := actual_centered_chart_flux_joint_smooth_on_target E
    s.chart_smooth s.inverse_smooth s.J (gradient f0) s.flux_smooth hdGrad
  have hBAt : ContDiffAt ℝ ∞ B (y,gradient w y) :=
    hB.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds ⟨hyT,mem_univ _⟩)
  have hScalar : ContDiffAt ℝ ∞ (fun q => B q (Fin.last m)) (y,gradient w y) :=
    (EuclideanSpace.proj (Fin.last m) : X →L[ℝ] ℝ).contDiff.contDiffAt.comp (y,gradient w y) hBAt
  exact ⟨hScalar,hA,actual_normal_scalar_flux_derivative_nonzero_of_posDef (Fin.last m)
    B y (gradient w y) (hBAt.differentiableAt (by simp)) hA⟩

end WeightedCalderon.CriticalRegularity
