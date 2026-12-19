module
public import ExteriorRelativeIntegral
public import ExteriorLogSourceBound
public import SourceExteriorWeakIdentity

/-! Source-only relative global exterior energy with genuine uniform data factors.
The original gamma weak Dirichlet state constructs SAME-U H2, actual
logarithmic source and the literal tested identity. The compact smooth
log extension supplies one genuine global first-derivative bound before
all original caps/states. Relative absorption retains rho inside both
energy and size integrals. Every outside constant is chosen from the
source, dimension and test power, independently of original caps and the
auxiliary TEST cap. No global gradient range, Moser or closure conclusion
is supplied. Reuse attributed actual source and constitutive/integral
proofs; new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_actual_source_exterior_relative_integral_energy {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ (b : Space (m+1) → ℝ) (O : Set (Space (m+1))) (K S N : ℝ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ IsOpen O ∧
      closure (D.carrier : Set (Space (m+1))) ⊆ O ∧
      (∀ x ∈ O,Real.exp (b x)=γ x) ∧ 0 < K ∧ 0 < S ∧ 0 < N ∧
      (∀ x,‖gradient b x‖ ≤ N) ∧
      ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 →
      U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p γ ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ r τ : ℝ,0 ≤ r → 0 < τ →
          Integrable (exteriorRelativeQuadraticEnergy p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ W)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          Integrable (cappedWeightedPowerSize p ε L r τ W)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (min 1 (p-1))^2 *
            (∫ x,exteriorRelativeQuadraticEnergy p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ W x
              ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤
          ((m+1 : ℕ) : ℝ)*(1+((m+1 : ℕ) : ℝ)^2*(r+2*S*(((m+1 : ℕ) : ℝ)*K^2+1)))*N^2*
            (∫ x,cappedWeightedPowerSize p ε L r τ W x
              ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨S,hS,henergy⟩ := exists_exterior_relative_integral_energy_bound
  obtain ⟨b,O,K,hb,hbc,hO,hcl,hweight,hK,hsource⟩ :=
    exists_actual_source_exterior_weak_testing_identity D p hp γ hγ f0 hf0
  obtain ⟨B0,N0,hB0,hN0,hbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  let N := N0+1
  have hN : 0 < N := by dsimp only [N];linarith
  have hDb (x : Space (m+1)) : ‖gradient b x‖ ≤ N := (hbound x).2.trans (by dsimp only [N];linarith)
  refine ⟨b,O,K,S,N,hb,hbc,hO,hcl,hweight,hK,hS,hN,hDb,?_⟩
  intro ε L hε hL U G hG htrace hweak
  obtain ⟨W,f,hW,hf,hidentity⟩ := hsource ε L hε hL U G hG htrace hweak
  have hfW : (f : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),gradient b x⟫_ℝ := by
    simpa only [hW] using hf
  refine ⟨W,hW,?_⟩
  intro r τ hr hτ
  obtain ⟨hP,hLoad,heq⟩ := hidentity r τ hr hτ
  have hA : 0 ≤ ((m+1 : ℕ) : ℝ)*K^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  obtain ⟨hE,hCost,hEstimate⟩ := henergy p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ hp hε hL hA hr hτ W f hP hLoad heq
  have hLog := exterior_normalized_log_source_integral_le D.carrier.isOpen D.bounded
    p ε L r τ hp hε hL hr hτ W b N hN.le hDb f hfW
  have hC : 0 ≤ ((m+1 : ℕ) : ℝ)*(1+((m+1 : ℕ) : ℝ)^2*(r+2*S*(((m+1 : ℕ) : ℝ)*K^2+1))) := by
    positivity
  have he := hEstimate.trans (mul_le_mul_of_nonneg_left hLog hC)
  refine ⟨hE,cappedWeightedPowerSize_integrable D.carrier.isOpen D.bounded p ε L r τ hp hε hL hr hτ W,?_⟩
  convert! he using 1 <;> ring

end WeightedCalderon.Extension
