module
public import SourceExteriorUncappedStep
public import FirstLogUniformExteriorUncappedStep
public import ExteriorNormalizedPower

/-! True source-only global normalized exterior Sobolev STEP.
The threshold B=n*K^2+2 is selected before all caps/states/test powers.
Same-U H2, all genuine nonlinear tests, vector Sobolev and auxiliary-cap
Fatou are discharged. Only the preceding finite moment is an explicit
induction input. No unknown gradient range, infinite estimate or original
closure regularity is assumed. Attributed adaptation with uniform domain-only first-log budget; Codex AI assembly of attributed proofs.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 250000

 theorem exists_first_log_uniform_exterior_normalized_sobolev_step {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J1 : ℝ) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ K S T N C : ℝ,0 < K ∧ 0 < S ∧ 0 < T ∧ 0 < N ∧ 0 < C ∧
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ D.carrier,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ r : ℝ,0 ≤ r →
        Integrable (fun x => exteriorNormalizedPowerSize (((m+1 : ℕ) : ℝ)*K^2+2)
          p ε L r (wkpGradientCLM U x))
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) →
        MemLp (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
          (exteriorNormalizedPowerMap (((m+1 : ℕ) : ℝ)*K^2+2) p ε L r)
            (wkpGradientCLM U x)) q
              (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (eLpNorm (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
          (exteriorNormalizedPowerMap (((m+1 : ℕ) : ℝ)*K^2+2) p ε L r)
            (wkpGradientCLM U x)) q
              (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal^2 ≤
          exteriorStepFactor (m+1) p K S T N C r *
            (∫ x,exteriorNormalizedPowerSize (((m+1 : ℕ) : ℝ)*K^2+2) p ε L r
              (wkpGradientCLM U x) ∂SobolevSpace.domainMeasure (m+1)
                (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨K,S,T,N,C,hK,hS,hT,hN,hC,hSource⟩ :=
    exists_first_log_uniform_exterior_uncapped_sobolev_step D p hp f0 hf0 J1 hJ1 hq2 hq
  refine ⟨K,S,T,N,C,hK,hS,hT,hN,hC,?_⟩
  intro b hb hbc hDb ε L hε hL U H hH htrace hweak
  obtain ⟨W,hW,hStep⟩ := hSource b hb hbc hDb ε L hε hL U H hH htrace hweak
  refine ⟨W,hW,?_⟩
  intro r hr hprevious
  let A := ((m+1 : ℕ) : ℝ)*K^2
  have hB : 0 < A+2 := by dsimp only [A];positivity
  have hprevW : Integrable (fun x => exteriorNormalizedPowerSize (A+2) p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
    simpa only [hW,A] using hprevious
  have hprevious' : Integrable (uncappedWeightedPowerSize p ε L r W)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
    have hh := hprevW.const_mul ((A+2)^(r/2))
    apply hh.congr
    exact Eventually.of_forall fun x => (uncapped_size_eq_exterior_normalized (A+2) p ε L r hB W x).symm
  obtain ⟨hm,hb⟩ := hStep r hr hprevious'
  have he := exterior_normalized_gain_of_uncapped_gain (A+2) p ε L r hB
    (fun x => nativeExteriorGate A (wkpGradientCLM U x)) W
      (exteriorStepFactor (m+1) p K S T N C r)
        (by simpa only [nativeExteriorFlux,hW,A] using hm)
        (by simpa only [nativeExteriorFlux,hW,A] using hb)
  simpa only [nativeExteriorFlux,hW,A] using he


end WeightedCalderon.Extension
