module
public import SingularPatchBoundaryTheorem
public import SingularRegularLift
public import SingularPhysicalConormalExtension
public import SmoothBoundaryLiftEquation

/-! Singular smooth collar-lift admissibility and genuine minimum independence
WITHOUT a supplied smooth comparison tensor. Compactness constructs the real
gradient bound, and the literal positive collar band gives the critical
constraint and actual energy integrability via the existing proved regular-lift
theorem. Thus neither lift admissibility nor a minimum-equality certificate is
an input. Source: arbitrary smooth collar lifts in Theorem 2.1.
Codex AI, reusing attributed actual singular recovery,
physical trace, lower-exponent and compact smooth Sobolev proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Set Filter TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped NNReal ENNReal InnerProductSpace Sobolev ContDiff Topology Gradient Distributions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem compact_regular_collar_lift_singular_admissible
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (C : ℝ) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (O : Set (Space (m+1))) (δ : ℝ) (hδ : 0 < δ)
    (hReg : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ O, δ ≤ ‖a x‖)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ O) :
    SingularRecovery.IsAdmissible γ a
      (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m+1)))) := D.domainMeasure_finite
  have hφ1 : ContDiff ℝ 1 φ.toFun := φ.contDiff.of_le (by simp)
  have hg : Continuous (gradient φ.toFun) :=
    (InnerProductSpace.toDual ℝ (Space (m+1))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hz (x : Space (m+1)) (hx : x ∉ tsupport φ.toFun) :
      gradient φ.toFun x = 0 := by
    simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]
  obtain ⟨B0,hB0⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hg.continuousOn
  let B := |B0|+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hGradBound (x : Space (m+1)) : ‖gradient φ.toFun x‖ ≤ B := by
    by_cases hx : x ∈ tsupport φ.toFun
    · exact (hB0 x hx).trans ((le_abs_self B0).trans (by dsimp only [B]; linarith))
    · rw [hz x hx,norm_zero]
      exact hB.le
  let G := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))
  have hGae : (G : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
      gradient φ.toFun :=
    (coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))).trans
      (compactBoundaryLift_gradient_ae D φ)
  have hGb : ∀ᵐ x ∂domainMeasure D.carrier, ‖G x‖ ≤ B := by
    filter_upwards [hGae] with x hx
    exact (congrArg norm hx).le.trans (hGradBound x)
  have hGw : ∀ᵐ x ∂domainMeasure D.carrier, G x = 0 ∨ δ ≤ ‖a x‖ := by
    filter_upwards [hGae,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
    by_cases hs : x ∈ tsupport φ.toFun
    · exact Or.inr (hReg x ⟨hxD,hφ hs⟩)
    · exact Or.inl (hx.trans (hz x hs))
  exact SingularRecovery.zero_admissible_of_regular_lift C δ B hp hp2 hC hδ hB
    γ a hγm ham hγnonneg hγhi G hGb hGw

theorem singular_smooth_collar_lift_minimum_independent
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    {γ u : Space (m+1) → ℝ} {a : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u a)
    (O : Set (Space (m+1))) (δ : ℝ) (hδ : 0 < δ)
    (hReg : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ O, δ ≤ ‖a x‖)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hφ : tsupport φ.toFun ⊆ O) (hψ : tsupport ψ.toFun ⊆ O)
    (hTrace : physicalTraceTwo D (compactBoundaryLift D φ) =
      physicalTraceTwo D (compactBoundaryLift D ψ)) :
    SingularRecovery.reducedQuadraticCost γ a
        (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))) =
      SingularRecovery.reducedQuadraticCost γ a
        (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D ψ))) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m+1)))) := D.domainMeasure_finite
  let C := coefficientBound D hγ
  let hNonneg := smoothWeight_nonneg_ae D hγ
  let Gφ := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))
  let Gψ := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D ψ))
  have hφa := compact_regular_collar_lift_singular_admissible D hp hp2 C
    (coefficientBound_nonneg D hγ) γ a hγ.aestronglyMeasurable
    hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
    O δ hδ hReg φ hφ
  have hψa := compact_regular_collar_lift_singular_admissible D hp hp2 C
    (coefficientBound_nonneg D hγ) γ a hγ.aestronglyMeasurable
    hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg (coefficientBound_upper D hγ)
    O δ hδ hReg ψ hψ
  obtain ⟨c,hc,hclo⟩ := hγ.lower_bound_on_closure D
  have hLower : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hclo x (subset_closure hx)
  have hRes := singular_quadraticField_residual_eq_of_physical_trace D hp hp2 γ a
    hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable hNonneg
    (compactBoundaryLift D φ) (compactBoundaryLift D ψ) hTrace hφa hψa
  have hMinφ := SingularCompletion.reducedQuadraticCost_eq_projection_norm c C hp hp2 hc
    (coefficientBound_nonneg D hγ) D.bounded γ a hγ.aestronglyMeasurable hLower
    (coefficientBound_upper D hγ) hu.2.1.gradient_memLp Gφ hφa
  have hMinψ := SingularCompletion.reducedQuadraticCost_eq_projection_norm c C hp hp2 hc
    (coefficientBound_nonneg D hγ) D.bounded γ a hγ.aestronglyMeasurable hLower
    (coefficientBound_upper D hγ) hu.2.1.gradient_memLp Gψ hψa
  exact hMinφ.trans ((congrArg (fun z => ‖z‖^2) hRes).trans hMinψ.symm)

end WeightedCalderon.WeakProblem
