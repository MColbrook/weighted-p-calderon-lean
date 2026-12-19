module
public import PhysicalMatrixTrialFlux
public import ParametricMatrixBoundaryForcing

/-! Actual classical conormal readout of the genuine physical matrix DN form.
A literal bilinear Gauss--Green argument is proved for compact ambient tests.
For an actual smooth canonical Dirichlet representative with its proved
homogeneous PDE, this identifies the actual all-H1 DN form on every compact
boundary test with the TRUE outward physical conormal flux. No DN readout
identity is an input. Codex AI; attributed native
matrix energy, actual Dirichlet state and PDEAtlas Gauss--Green reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem physical_matrix_bilinear_GaussGreen
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    letI := D.geometricAtlas
    Integrable (fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux A φ.toFun) x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1))
        (compactBoundaryLift D φ) (compactBoundaryLift D χ)-
      ⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA φ,
        wkpBaseCoordinateCLM (compactBoundaryLift D χ)⟫_ℝ=
      ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux A φ.toFun) x
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  let μ := domainMeasure D.carrier
  let U := compactBoundaryLift D φ
  let W := compactBoundaryLift D χ
  let F := classicalSmoothMatrixFlux A φ.toFun
  let V : Space (m+1) → Space (m+1) := fun x => χ.toFun x • F x
  let q := matrixBoundaryForcing A hA φ
  let f := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA φ
  let r := wkpBaseCoordinateCLM W
  have hcφ : ContDiff ℝ 1 φ.toFun := φ.contDiff.of_le (by simp)
  have hcχ : ContDiff ℝ 1 χ.toFun := χ.contDiff.of_le (by simp)
  have hF : ContDiff ℝ 1 F :=
    classicalSmoothMatrixFlux_contDiff_one A hA φ.toFun (φ.contDiff.of_le (by simp))
  have hV : ContDiff ℝ 1 V := hcχ.smul hF
  have he := nativeH1MatrixEnergy_classical_representatives D A hA U W φ.toFun χ.toFun
    hcφ hcχ (compactBoundaryLift_base_ae D φ) (compactBoundaryLift_base_ae D χ)
  have hpair : (fun x => ⟪f x,r x⟫_ℝ)=ᵐ[μ] fun x => q x*χ.toFun x := by
    filter_upwards [matrixBoundaryForcingLp_ae (D.carrier : Set (Space (m+1))) A hA φ,
      compactBoundaryLift_base_ae D χ] with x hx hy
    simp only [Real.inner_apply]
    change f x*r x=q x*χ.toFun x
    rw [show f x=q x from hx,show r x=χ.toFun x from hy]
  have hi : Integrable (fun x => q x*χ.toFun x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) f r).congr hpair
  have hinner : ⟪f,r⟫_ℝ=∫ x,q x*χ.toFun x ∂μ :=
    (L2.inner_def f r).trans (integral_congr_ae hpair)
  have hdiv (x : Space (m+1)) :
      PDE.divergence V x=⟪F x,gradient χ.toFun x⟫_ℝ-q x*χ.toFun x := by
    change PDE.divergence (fun y => χ.toFun y • F y) x=_
    rw [PDE.Analysis.divergence_smul (hcχ.differentiable_one x) (hF.differentiable_one x)]
    change (fderiv ℝ χ.toFun x) (F x)+
      χ.toFun x*PDE.divergence (classicalSmoothMatrixFlux A φ.toFun) x=_
    rw [classicalSmoothMatrixFlux_divergence_eq_neg_forcing A hA φ x,
      real_inner_comm,inner_gradient_left]
    change (fderiv ℝ χ.toFun x) (F x)+χ.toFun x*(-q x)=
      (fderiv ℝ χ.toFun x) (F x)-q x*χ.toFun x
    ring
  have hn : SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) V=
      fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x :=
    SobolevSpace.Trace.C1.normalFlux_smul χ.toFun F
  have hb : Integrable
      (fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) := by
    rw [←hn]
    exact SobolevSpace.Trace.C1.integrable_normalFlux (Ω := D.carrier) hV.continuous.continuousOn
  have hgg : (∫ x,PDE.divergence V x ∂μ)=
      ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
    change (∫ x in D.carrier,PDE.divergence V x)=_
    rw [SobolevSpace.Boundary.Flux.integral_divergence_eq_normalFlux D.hasC1GraphBoundary hV,hn]
  have hbulk : (∫ x,PDE.divergence V x ∂μ)=
      (∫ x,⟪F x,gradient χ.toFun x⟫_ℝ ∂μ)-(∫ x,q x*χ.toFun x ∂μ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),integral_sub he.1 hi]
  refine ⟨hb,?_⟩
  change nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) U W-⟪f,r⟫_ℝ=_
  rw [he.2,hinner]
  exact hbulk.symm.trans hgg

theorem matrixPhysicalBoundaryForm_actual_classical_conormal
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hState : compactBoundaryLift D ψ=matrixBoundaryDirichletState D G hG hA φ)
    (hPDE : ∀ x∈(D.carrier : Set (Space (m+1))),
      CalderonN.Elliptic.Lop (fun i j x => G x i j) ψ.toFun x=0)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    letI := D.geometricAtlas
    Integrable (fun x => χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux G ψ.toFun) x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D χ))=
      ∫ x,χ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux G ψ.toFun) x
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  have hzero : matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG ψ=0 := by
    apply Lp.ext
    filter_upwards [matrixBoundaryForcingLp_ae (D.carrier : Set (Space (m+1))) G hG ψ,
      ae_restrict_mem D.carrier.isOpen.measurableSet,
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := domainMeasure D.carrier))] with x hx hxD hz
    rw [hx,matrixBoundaryForcing_eq_negativeLop,hPDE x hxD,neg_zero]
    exact hz.symm
  have ht : physicalFractionalTraceTwo D (compactBoundaryLift D ψ)=
      physicalFractionalTraceTwo D (compactBoundaryLift D φ) := by
    rw [hState]
    exact matrixBoundaryDirichletState_fractionalTrace D G hG hA φ
  have hForm := matrixPhysicalBoundaryForm_trial_energy D G hG hA ψ χ
  rw [hzero,inner_zero_left,sub_zero,ht] at hForm
  obtain ⟨hI,hGG⟩ := physical_matrix_bilinear_GaussGreen D G hG ψ χ
  rw [hzero,inner_zero_left,sub_zero] at hGG
  exact ⟨hI,hForm.trans hGG⟩

end WeightedCalderon.GreenSource
