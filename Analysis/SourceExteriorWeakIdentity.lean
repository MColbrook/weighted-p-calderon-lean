module
public import GlobalExteriorWeakIdentity
public import SourceExteriorCappedTests
public import SourceCappedDivergenceSystem
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-! Original source weak PDE gives the literal global exterior tensor identity.
The true SAME-state H2, actual logarithmic L2 source, bounded Jacobian
classes and all-H10 component equations are CONSTRUCTED. Independently
constructed H2 graphs are identified by real weak-derivative uniqueness.
Actual source-only nonlinear H10 tests then give genuine integrability and
the literal principal/source integral identity for every exterior power.
No H2, gradient cap, test/integrability/energy or linearization certificate
is supplied. Reuse attributed actual source constructors, native weak graph
uniqueness, global tail tests and the true tensor testing bridge.
New source assembly Codex AI.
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

 theorem native_H2_eq_of_lower_eq {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (W Z : WkpSpaceOn n 2 2 Ω)
    (heq : lowerOrderCLM (by omega : 1 ≤ 2) W=lowerOrderCLM (by omega : 1 ≤ 2) Z) : W=Z := by
  apply WkpSpaceOn.ext_of_base_ae hΩ
  have hb := congrArg (fun U : WkpSpaceOn n 1 2 Ω => baseRepresentative U) heq
  have hh : baseRepresentative W=baseRepresentative Z := by
    simpa only [baseRepresentative_lowerOrderCLM] using hb
  exact EventuallyEq.of_eq hh

 theorem exists_actual_source_exterior_weak_testing_identity {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ (b : Space (m+1) → ℝ) (O : Set (Space (m+1))) (K : ℝ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ IsOpen O ∧
      closure (D.carrier : Set (Space (m+1))) ⊆ O ∧
      (∀ x ∈ O,Real.exp (b x)=γ x) ∧ 0 < K ∧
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
      ∃ (W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))))
        (f : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ((f : Space (m+1) → ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),gradient b x⟫_ℝ) ∧
        ∀ r τ : ℝ,0 ≤ r → 0 < τ →
          Integrable (exteriorPrincipalDensity p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ W)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          Integrable (exteriorLoadDensity f (((m+1 : ℕ) : ℝ)*K^2) r τ W)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,exteriorPrincipalDensity p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ W x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=
          -(∫ x,exteriorLoadDensity f (((m+1 : ℕ) : ℝ)*K^2) r τ W x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨b,O,hb,hbc,hO,hcl,hweight,hsource⟩ :=
    exists_actual_source_capped_global_divergence_system D p hp γ hγ f0 hf0
  obtain ⟨K,hK,htests⟩ := exists_actual_source_exterior_capped_gradient_tests D p hp γ hγ f0 hf0
  refine ⟨b,O,K,hb,hbc,hO,hcl,hweight,hK,?_⟩
  intro ε L hε hL U G hG htrace hweak
  obtain ⟨W,f,B,hW,hf,hB,hBnorm,hBell,hBsym,hEquation⟩ := hsource ε L hε hL G U hG htrace hweak
  obtain ⟨Z,hZ,hT⟩ := htests ε L hε hL U G hG htrace hweak
  have hZW : Z=W := native_H2_eq_of_lower_eq D.carrier.isOpen Z W (hZ.trans hW.symm)
  subst Z
  refine ⟨W,f,hW,hf,?_⟩
  intro r τ hr hτ
  obtain ⟨T,hBase,hDT⟩ := hT r τ hr hτ
  apply exterior_weak_testing_integral_identity p ε L (((m+1 : ℕ) : ℝ)*K^2) r τ hε hL hτ W B f (T := T)
  · simpa only [hW] using hB
  · exact hEquation
  · simpa only [hW] using hDT

end WeightedCalderon.Extension
