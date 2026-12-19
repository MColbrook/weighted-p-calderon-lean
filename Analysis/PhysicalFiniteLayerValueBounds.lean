module
public import PhysicalComplexTrialComponents
public import Proof.CalderonPatch.BoundaryTrialWaveBounds

/-! Actual uniform physical values and L2 base norms of finite layers.
The genuine inward-side chart identity and the literal zero extension
transport the proved positive-height finite-wave bound. Finite volume
and actual native base representatives give both real-component L2
norm bounds. Constants precede h and every compact trial with the same
literal formula; no trial norm or source/residual certificate is an
input. Every finite order, including zero, is permitted for THIS value
bound. The forcing cancellation still separately requires positive order.
New Codex AI; attributed pinned finite-wave
bounds, physical compact lifts and Mathlib Lp norm calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_signed_zeroExtension_norm_le_inward
    {Ω : Set (Space (m+1))}
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hside : ∀ z∈Ψ.source,Ψ z∈Ω ↔ 0 < z 0)
    (V : Space m × ℝ → ℂ) {C : ℝ} (hC : 0≤C)
    (hV : ∀ y : Space m,∀ t : ℝ,0≤t → ‖V (y,t)‖≤C) :
    ∀ x∈Ω,‖physicalChartZeroExtension Ψ (V ∘ signedLayerCoordinates.symm) x‖≤C := by
  intro x hx
  by_cases hxt : x∈Ψ.target
  · let z := Ψ.symm x
    have hz : z∈Ψ.source := Ψ.map_target hxt
    have hinside : Ψ z∈Ω := by simpa only [z,Ψ.right_inv hxt] using hx
    have hp : 0<z 0 := (hside z hz).mp hinside
    have he : (signedLayerCoordinates.symm z).2=z 0 := by
      have hh := signedLayerCoordinates_height (signedLayerCoordinates.symm z)
      rw [signedLayerCoordinates.apply_symm_apply] at hh
      exact hh.symm
    have hpos : 0≤(signedLayerCoordinates.symm z).2 := by rw [he];exact hp.le
    simpa only [physicalChartZeroExtension,indicator_of_mem hxt,Function.comp_apply,z] using
      hV (signedLayerCoordinates.symm z).1 (signedLayerCoordinates.symm z).2 hpos
  · simpa only [physicalChartZeroExtension,indicator_of_notMem hxt,norm_zero] using hC

theorem exists_physical_finite_layer_value_bounds
    (D : SmoothBoundedDomain (m+1))
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    {U : Set (Space m)} (hU : IsOpen U) {ξ : Fin m → ℝ}
    (B : BoundaryLayerCoefficients ξ U) {K : Set (Space m)} (hK : IsCompact K) (hKU : K⊆U)
    (a : Space m → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y∉K,a y=0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) :
    ∃ C₀ C₂ : ℝ,0≤C₀ ∧ 0≤C₂ ∧ ∀ h : ℝ,0<h → h≤1 →
      ∀ φ : 𝓓((⊤ : Opens (Space (m+1))),ℂ),
        φ.toFun=physicalChartZeroExtension Ψ (B.finiteWave a η M h ∘ signedLayerCoordinates.symm) →
        (∀ x∈(D.carrier : Set (Space (m+1))),‖φ.toFun x‖≤C₀) ∧
        ‖wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM))‖≤C₂ ∧
        ‖wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM))‖≤C₂ := by
  let μ := SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  let mass : ℝ := (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)
  have hmass : 0 ≤ mass := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  obtain ⟨C,hC,hWave⟩ := B.exists_finiteWave_norm_bound hU hK hKU a ha ha0 η M
  refine ⟨C,mass*C,hC,mul_nonneg hmass hC,?_⟩
  intro h hh hh1 φ hφ
  have hb : ∀ x∈(D.carrier : Set (Space (m+1))),‖φ.toFun x‖≤C := by
    rw [hφ]
    exact physical_signed_zeroExtension_norm_le_inward Ψ hside (B.finiteWave a η M h) hC (hWave h hh hh1)
  have hL (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ,‖L z‖≤‖z‖) :
      ‖wkpBaseCoordinateCLM (compactBoundaryLift D (physicalComplexTrialComponent φ L))‖≤ mass*C := by
    apply Lp.norm_le_of_ae_bound hC
    filter_upwards [compactBoundaryLift_base_ae D (physicalComplexTrialComponent φ L),
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hΩ
    rw [hx]
    exact (hL (φ.toFun x)).trans (hb x hΩ)
  refine ⟨hb,hL Complex.reCLM ?_,hL Complex.imCLM ?_⟩
  · intro z
    simpa only [Complex.reCLM_apply,Real.norm_eq_abs] using Complex.abs_re_le_norm z
  · intro z
    simpa only [Complex.imCLM_apply,Real.norm_eq_abs] using Complex.abs_im_le_norm z

end WeightedCalderon.GreenSource
