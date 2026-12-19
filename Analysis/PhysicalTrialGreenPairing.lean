module
public import PhysicalMatrixTrialFlux
public import PhysicalDNLayerEnergyApproximation

/-! The genuine native compact-trial Green pairing is exactly the
physical nonhomogeneous volume pairing. Its complex version sums the
two real components. Actual weak-coordinate representatives and the
literal canonical forcing prove the identity, with all integrability
derived. No harmonic-trial or boundary-energy certificate is an input.
This is a new Codex AI assembly of the attributed
native matrix energy, true L2 source and classical flux foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalTrialGreenDim : Fact (0 < m+1) := ⟨by omega⟩

def physicalMatrixTrialGreen (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) : ℝ :=
  nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1))
      (compactBoundaryLift D φ) (compactBoundaryLift D ψ)-
    ⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA φ,
      wkpBaseCoordinateCLM (compactBoundaryLift D ψ)⟫_ℝ

theorem physicalMatrixTrialGreen_eq_integral
    (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    Integrable (fun x => ⟪classicalSmoothMatrixFlux A φ.toFun x,gradient ψ.toFun x⟫_ℝ-
      ψ.toFun x*matrixBoundaryForcing A hA φ x) (domainMeasure D.carrier) ∧
      physicalMatrixTrialGreen D A hA φ ψ=
        ∫ x,⟪classicalSmoothMatrixFlux A φ.toFun x,gradient ψ.toFun x⟫_ℝ-
          ψ.toFun x*matrixBoundaryForcing A hA φ x ∂domainMeasure D.carrier := by
  let μ := domainMeasure D.carrier
  let f := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA φ
  let r := wkpBaseCoordinateCLM (compactBoundaryLift D ψ)
  have he := nativeH1MatrixEnergy_classical_representatives D A hA
    (compactBoundaryLift D φ) (compactBoundaryLift D ψ) φ.toFun ψ.toFun
    (φ.contDiff.of_le (by simp)) (ψ.contDiff.of_le (by simp))
    (compactBoundaryLift_base_ae D φ) (compactBoundaryLift_base_ae D ψ)
  have hpair : (fun x => ⟪f x,r x⟫_ℝ) =ᵐ[μ]
      fun x => ψ.toFun x*matrixBoundaryForcing A hA φ x := by
    filter_upwards [matrixBoundaryForcingLp_ae (D.carrier : Set (Space (m+1))) A hA φ,
      compactBoundaryLift_base_ae D ψ] with x hx hy
    change f x=matrixBoundaryForcing A hA φ x at hx
    change r x=ψ.toFun x at hy
    rw [Real.inner_apply,hx,hy,mul_comm]
  have hi : Integrable (fun x => ψ.toFun x*matrixBoundaryForcing A hA φ x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) f r).congr hpair
  have hinner : ⟪f,r⟫_ℝ=
      ∫ x,ψ.toFun x*matrixBoundaryForcing A hA φ x ∂μ :=
    (L2.inner_def f r).trans (integral_congr_ae hpair)
  refine ⟨he.1.sub hi,?_⟩
  change nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D A hA 1))
      (compactBoundaryLift D φ) (compactBoundaryLift D ψ)-⟪f,r⟫_ℝ=_
  rw [he.2,hinner,integral_sub he.1 hi]

def physicalComplexMatrixGreen (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ)) : ℝ :=
  physicalMatrixTrialGreen D A hA (physicalComplexTrialComponent φ Complex.reCLM)
      (physicalComplexTrialComponent φ Complex.reCLM)+
    physicalMatrixTrialGreen D A hA (physicalComplexTrialComponent φ Complex.imCLM)
      (physicalComplexTrialComponent φ Complex.imCLM)

theorem physicalComplexMatrixGreen_eq_liftEnergy_sub_load
    (D : SmoothBoundedDomain (m+1))
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ)) :
    physicalComplexMatrixGreen D A hA φ=physicalComplexMatrixLiftEnergy D A hA φ-
      (⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
          (physicalComplexTrialComponent φ Complex.reCLM),
        wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM))⟫_ℝ+
       ⟪matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) A hA
          (physicalComplexTrialComponent φ Complex.imCLM),
        wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM))⟫_ℝ) := by
  dsimp only [physicalComplexMatrixGreen,physicalMatrixTrialGreen,physicalComplexMatrixLiftEnergy]
  ring

end WeightedCalderon.GreenSource
