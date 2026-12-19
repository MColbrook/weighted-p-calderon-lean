module
public import C1SmoothMatrixFlux
public import MatrixPhysicalTrialEnergy
public import PDE.Spaces.Sobolev.Boundary.Flux.GaussGreen.Vector

/-! Literal PHYSICAL nonhomogeneous Gauss--Green identity for compact
ambient matrix trial functions. The canonical forcing is the TRUE
negative divergence of the actual matrix flux. Native weak-coordinate
identification and actual boundary Gauss--Green give the lift energy
minus the real forcing/value pairing as the physical outward conormal
boundary integral. No harmonic trial, flux identity, boundary readout,
normal chart or native manifold-DN certificate is supplied.
New Codex AI; attributed genuine compact forcing,
weak uniqueness and PDEAtlas Team GaussGreen.Vector (Apache-2.0,
5667695a5658fd715b2b0066e961f33fe056b258) are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem classicalSmoothMatrixFlux_divergence_eq_neg_forcing
    {n : ℕ} (A : CalderonN.MetricField n) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (x : Space n) :
    PDE.divergence (classicalSmoothMatrixFlux A φ.toFun) x=
      -matrixBoundaryForcing A hA φ x := by
  rw [matrixBoundaryForcing_apply,neg_neg]
  rfl

theorem physical_matrix_trial_GaussGreen
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    letI := D.geometricAtlas
    Integrable (fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
      (classicalSmoothMatrixFlux A φ.toFun) x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
    nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1))
        (compactBoundaryLift D φ) (compactBoundaryLift D φ)-
      ⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA φ,
        wkpBaseCoordinateCLM (compactBoundaryLift D φ)⟫_ℝ=
      ∫ x,φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux A φ.toFun) x
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  let μ := domainMeasure D.carrier
  let U := compactBoundaryLift D φ
  let F := classicalSmoothMatrixFlux A φ.toFun
  let V : Space (m+1) → Space (m+1) := fun x => φ.toFun x • F x
  let q := matrixBoundaryForcing A hA φ
  let f := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA φ
  let r := wkpBaseCoordinateCLM U
  have hc : ContDiff ℝ 1 φ.toFun := φ.contDiff.of_le (by simp)
  have hF : ContDiff ℝ 1 F := classicalSmoothMatrixFlux_contDiff_one A hA φ.toFun
    (φ.contDiff.of_le (by simp))
  have hV : ContDiff ℝ 1 V := hc.smul hF
  have he := nativeH1MatrixEnergy_classical_representatives D A hA U U φ.toFun φ.toFun
    hc hc (compactBoundaryLift_base_ae D φ) (compactBoundaryLift_base_ae D φ)
  have hpair : (fun x => ⟪f x,r x⟫_ℝ) =ᵐ[μ] fun x => q x*φ.toFun x := by
    filter_upwards [matrixBoundaryForcingLp_ae (D.carrier : Set (Space (m+1))) A hA φ,
      compactBoundaryLift_base_ae D φ] with x hx hy
    simp only [Real.inner_apply]
    change f x*r x=q x*φ.toFun x
    rw [show f x=q x from hx,show r x=φ.toFun x from hy]
  have hi : Integrable (fun x => q x*φ.toFun x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) f r).congr hpair
  have hinner : ⟪f,r⟫_ℝ=∫ x,q x*φ.toFun x ∂μ :=
    (L2.inner_def f r).trans (integral_congr_ae hpair)
  have hdiv (x : Space (m+1)) :
      PDE.divergence V x=⟪F x,gradient φ.toFun x⟫_ℝ-q x*φ.toFun x := by
    change PDE.divergence (fun y => φ.toFun y • F y) x=_
    rw [PDE.Analysis.divergence_smul (hc.differentiable_one x) (hF.differentiable_one x)]
    change (fderiv ℝ φ.toFun x) (F x)+
      φ.toFun x*PDE.divergence (classicalSmoothMatrixFlux A φ.toFun) x=_
    rw [classicalSmoothMatrixFlux_divergence_eq_neg_forcing A hA φ x,
      real_inner_comm,inner_gradient_left]
    change (fderiv ℝ φ.toFun x) (F x)+φ.toFun x*(-q x)=
      (fderiv ℝ φ.toFun x) (F x)-q x*φ.toFun x
    ring
  have hn : SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) V=
      fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x :=
    SobolevSpace.Trace.C1.normalFlux_smul φ.toFun F
  have hb : Integrable
      (fun x => φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) := by
    rw [←hn]
    exact SobolevSpace.Trace.C1.integrable_normalFlux (Ω := D.carrier) hV.continuous.continuousOn
  have hgg : (∫ x,PDE.divergence V x ∂μ)=
      ∫ x,φ.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
    change (∫ x in D.carrier,PDE.divergence V x)=_
    rw [SobolevSpace.Boundary.Flux.integral_divergence_eq_normalFlux D.hasC1GraphBoundary hV,hn]
  have hbulk : (∫ x,PDE.divergence V x ∂μ)=
      (∫ x,⟪F x,gradient φ.toFun x⟫_ℝ ∂μ)-(∫ x,q x*φ.toFun x ∂μ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),integral_sub he.1 hi]
  refine ⟨hb,?_⟩
  change nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) U U-
    ⟪f,r⟫_ℝ=_
  rw [he.2,hinner]
  exact hbulk.symm.trans hgg

end WeightedCalderon.GreenSource
