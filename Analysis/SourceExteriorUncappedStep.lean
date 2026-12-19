module
public import SourceExteriorSobolev
public import ExteriorVectorLp
public import ExteriorUncappedGain

/-! True global exterior vector Sobolev step with the auxiliary TEST cap removed.
Only original smooth weighted source data precede the fixed constants. The
actual SAME-U H2 state, every nonlinear H10 test, component/vector Lq gains
and the auxiliary-cap Fatou limit are constructed. The preceding finite
moment remains the explicit induction input. No infinite recurrence, unknown
gradient bound, constitutive-cap limit or original closure regularity is
assumed. Reuse attributed accepted source/finite-Lp/Fatou proofs; assembly
Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 250000

 def exteriorStepFactor (n : ℕ) (p K S T N C r : ℝ) : ℝ :=
    ((n : ℝ)^2*C^2*(2*(cappedPowerFactor p r)^2+4*T*((n : ℝ)*K^2+1))*
      (1+(n : ℝ)^2*(r+2*S*((n : ℝ)*K^2+1)))*N^2)/(min 1 (p-1))^2

 theorem exteriorStepFactor_nonneg (n : ℕ) (p K S T N C r : ℝ)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hr : 0 ≤ r) :
    0 ≤ exteriorStepFactor n p K S T N C r := by
  unfold exteriorStepFactor
  positivity

 theorem exists_actual_source_exterior_uncapped_sobolev_step {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ K S T N C : ℝ,0 < K ∧ 0 < S ∧ 0 < T ∧ 0 < N ∧ 0 < C ∧
      ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p γ ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ r : ℝ,0 ≤ r →
        Integrable (uncappedWeightedPowerSize p ε L r W)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) →
        MemLp (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
          (uncappedWeightedPowerMap p ε L r) (wkpGradientCLM U x)) q
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (eLpNorm (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
          (uncappedWeightedPowerMap p ε L r) (wkpGradientCLM U x)) q
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal^2 ≤
          exteriorStepFactor (m+1) p K S T N C r *
            (∫ x,uncappedWeightedPowerSize p ε L r W x
              ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨b,O,K,S,T,N,C,hb,hbc,hO,hcl,hweight,hK,hS,hT,hN,hC,hDb,hSource⟩ :=
    exists_actual_source_exterior_weighted_sobolev_step D p hp γ hγ f0 hf0 hq2 hq
  refine ⟨K,S,T,N,C,hK,hS,hT,hN,hC,?_⟩
  intro ε L hε hL U H hH htrace hweak
  obtain ⟨W,hW,hStep⟩ := hSource ε L hε hL U H hH htrace hweak
  refine ⟨W,hW,?_⟩
  intro r hr hprevious
  letI : Fact (1 ≤ q) := ⟨(by norm_num : (1 : ENNReal) ≤ 2).trans hq2⟩
  have hμ : 0 < (min 1 (p-1))^2 := sq_pos_of_pos (lt_min (by norm_num) (by linarith))
  have hfactor := exteriorStepFactor_nonneg (m+1) p K S T N C r hS.le hT.le hr
  have hcap : ∀ τ : ℝ,0 < τ →
      MemLp (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
        (cappedWeightedPowerMap p ε L r τ)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      Integrable (cappedWeightedPowerSize p ε L r τ W)
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (eLpNorm (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
        (cappedWeightedPowerMap p ε L r τ)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal^2 ≤
        exteriorStepFactor (m+1) p K S T N C r *
          (∫ x,cappedWeightedPowerSize p ε L r τ W x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
    intro τ hτ
    obtain ⟨G,hG,hSize,hMem,hInt,hGain⟩ := hStep r τ hr hτ
    obtain ⟨hm,hn⟩ := exterior_weighted_vector_memLp_norm_sq p ε L
      (((m+1 : ℕ) : ℝ)*K^2) r τ U G hG hMem
    refine ⟨by simpa only [hW] using hm,hInt,?_⟩
    let V := (eLpNorm (fun x => nativeExteriorFlux (((m+1 : ℕ) : ℝ)*K^2)
      (cappedWeightedPowerMap p ε L r τ) (wkpGradientCLM U x)) q
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal^2
    let I := ∫ x,cappedWeightedPowerSize p ε L r τ W x
      ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
    let P := ((m+1 : ℕ) : ℝ)^2*C^2*
      (2*(cappedPowerFactor p r)^2+4*T*(((m+1 : ℕ) : ℝ)*K^2+1))*
      (1+((m+1 : ℕ) : ℝ)^2*(r+2*S*(((m+1 : ℕ) : ℝ)*K^2+1)))*N^2
    have h1 := mul_le_mul_of_nonneg_left hn (sq_nonneg (min 1 (p-1)))
    have h2 := mul_le_mul_of_nonneg_left hGain (Nat.cast_nonneg (m+1) : (0 : ℝ) ≤ ((m+1 : ℕ) : ℝ))
    have hh : V*(min 1 (p-1))^2 ≤ P*I := by
      calc
        V*(min 1 (p-1))^2 = (min 1 (p-1))^2*V := by ring
        _ ≤ _ := h1
        _ = ((m+1 : ℕ) : ℝ)*((min 1 (p-1))^2*
          (∑ i : Fin (m+1),((eLpNorm (baseCoordCLM (G i)) q
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))).toReal)^2)) := by ring
        _ ≤ _ := h2
        _ = _ := by dsimp only [P,I];ring
    have hd := (le_div_iff₀ hμ).2 hh
    have hb : V ≤ exteriorStepFactor (m+1) p K S T N C r*I := by
      exact hd.trans_eq (by dsimp only [exteriorStepFactor,P];simp only [div_eq_mul_inv];ring)
    simpa only [V,I,hW] using hb
  have he := uncapped_exterior_weighted_gain_of_capped_gains p ε L
    (((m+1 : ℕ) : ℝ)*K^2) r hε hL hr W
      (exteriorStepFactor (m+1) p K S T N C r) hfactor hprevious hcap
  simpa only [hW] using he

end WeightedCalderon.Extension
