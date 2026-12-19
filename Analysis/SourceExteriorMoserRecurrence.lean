module
public import SourceExteriorNormalizedStep
public import ExteriorMoserFactors
public import ExteriorMomentStep
public import GradientMoserEnergyRecurrence
public import CappedUniformMinimizerEnergy

/-! The actual ORIGINAL weighted capped Dirichlet PDE constructs a genuine
GLOBAL all-p Moser sequence. Every finite moment is proved by induction
from the true L2 relative energy and the actual global Sobolev STEP.
One source threshold and geometric recurrence constants precede every
original cap and any chosen actual weak affine H1 state. No H2, test,
energy recurrence, unknown gradient band or original closure regularity
is a supplied certificate. Infinite-product/essential-bound passage is
separate. Reuse attributed accepted source/trace/Fatou/Sobolev and Analytic
AI's exact real Moser algebra; new global assembly Codex AI.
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

 def exteriorMoserEnergy {n : ℕ} {Ω : Set (Space n)}
    (A p ε L χ : ℝ) (U : WkpSpaceOn n 1 2 Ω) (j : ℕ) : ℝ :=
    (SobolevSpace.domainMeasure n Ω).real univ+1+
      ∫ x,exteriorNormalizedPowerSize (A+2) p ε L (gradientMoserPower p χ j)
        (wkpGradientCLM U x) ∂SobolevSpace.domainMeasure n Ω

 theorem exists_actual_source_global_exterior_moser_recurrence {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) :
    ∃ K C B : ℝ,0 < K ∧ 1 ≤ C ∧ 1 ≤ B ∧
      ∀ ε : ℝ,0 < ε → ε ≤ 1 → ∀ L : ℝ,1 ≤ L →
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
        (∀ j,Integrable (fun x => exteriorNormalizedPowerSize (((m+1 : ℕ) : ℝ)*K^2+2)
          p ε L (gradientMoserPower p (q.toReal/2) j) (wkpGradientCLM U x))
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
        (∀ j,1 ≤ exteriorMoserEnergy (((m+1 : ℕ) : ℝ)*K^2) p ε L (q.toReal/2) U j) ∧
        (∀ j,exteriorMoserEnergy (((m+1 : ℕ) : ℝ)*K^2) p ε L (q.toReal/2) U (j+1) ≤
          (C*B^j*exteriorMoserEnergy (((m+1 : ℕ) : ℝ)*K^2) p ε L (q.toReal/2) U j)^(q.toReal/2)) := by
  have hqtop : q ≠ ⊤ := ne_of_lt (hq.trans_lt ENNReal.coe_lt_top)
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0 : ENNReal) < 2).trans hq2)
  have hqReal : (2 : ℝ) < q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hqtop hq2
  let χ := q.toReal/2
  have hχ : 1 < χ := by dsimp only [χ];linarith
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := ⟨by
    change volume.restrict (D.carrier : Set (Space (m+1))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt D.bounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨K,S,T,N,Cs,hK,hS,hT,hN,hCs,hSource⟩ :=
    exists_actual_source_exterior_normalized_sobolev_step D p hp γ hγ f0 hf0 hq2.le hq
  let A := ((m+1 : ℕ) : ℝ)*K^2
  have hA : 0 ≤ A := by dsimp only [A];positivity
  let μ0 := (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))).real univ
  have hμ0 : 0 ≤ μ0 := ENNReal.toReal_nonneg
  let Kg := exteriorPowerGrowthConstant A p χ
  have hKg : 0 ≤ Kg := by
    have hc := cappedIterationLowerConstant_pos p
    dsimp only [Kg,exteriorPowerGrowthConstant]
    positivity
  let Cbar := exteriorMoserStepBound (m+1) p K S T N Cs
  let B := χ^3
  let C := (2+2*Kg)*Cbar
  have hCbar : 1 ≤ Cbar := exteriorMoserStepBound_one_le (m+1) p K S T N Cs hp hS.le hT.le
  have hB : 1 ≤ B := one_le_pow₀ hχ.le
  have hC : 1 ≤ C := by dsimp only [C];nlinarith only [hCbar,hKg,mul_nonneg hKg (zero_le_one.trans hCbar)]
  refine ⟨K,C,B,hK,hC,hB,?_⟩
  intro ε hε hε1 L hL U H hH htrace hweak
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨W,hW,hStep⟩ := hSource ε L hε hLp U H hH htrace hweak
  let Q := fun x => wkpGradientCLM U x
  let I := fun j => ∫ x,exteriorNormalizedPowerSize (A+2) p ε L (gradientMoserPower p χ j) (Q x)
    ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
  let E := exteriorMoserEnergy A p ε L χ U
  let F := fun j => exteriorStepFactor (m+1) p K S T N Cs (gradientMoserPower p χ j)
  have hQ : AEStronglyMeasurable Q (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) :=
    Lp.aestronglyMeasurable (wkpGradientCLM U)
  have hpower (j) : nextCappedTestPower p χ (gradientMoserPower p χ j)=gradientMoserPower p χ (j+1) := by
    rw [nextCappedTestPower,← gradientMoserPower_succ]
  have hMom : ∀ j,Integrable (fun x => exteriorNormalizedPowerSize (A+2) p ε L
      (gradientMoserPower p χ j) (Q x))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
    intro j
    induction j with
    | zero =>
      have hi := nativeCappedRelativeSize_integrable p ε L hp hε hLp U
      simpa only [gradientMoserPower,pow_zero,sub_self,mul_zero,exteriorNormalizedPowerSize,
        zero_div,Real.rpow_zero,mul_one,Q,nativeCappedRelativeSize] using! hi
    | succ j ih =>
      obtain ⟨hm,hb⟩ := hStep (gradientMoserPower p χ j) (gradientMoserPower_nonneg p χ hp hχ.le j) ih
      obtain ⟨hnext,_⟩ := exterior_normalized_moment_step hq0 hqtop A p ε L
        (gradientMoserPower p χ j) (F j*I j) hA hp hε hε1 hL hχ.le
          (gradientMoserPower_nonneg p χ hp hχ.le j) hQ hm hb
      rw [hpower j] at hnext
      have hh := hnext.sub (integrable_const (1 : ℝ))
      convert! hh using 1
      funext x
      simp only [Pi.sub_apply,Pi.add_apply]
      ring
  have hI0 (j) : 0 ≤ I j := integral_nonneg fun x =>
    exteriorNormalizedPowerSize_nonneg (A+2) p ε L _ (by linarith) hε hLp _
  have hEbase (j) : μ0+1 ≤ E j := by
    change μ0+1 ≤ μ0+1+I j
    exact le_add_of_nonneg_right (hI0 j)
  have hE1 (j) : 1 ≤ E j := (show 1 ≤ μ0+1 by linarith).trans (hEbase j)
  have hIE (j) : I j ≤ E j := by
    change I j ≤ μ0+1+I j
    linarith only [hμ0]
  have hF0 (j) : 0 ≤ F j := exteriorStepFactor_nonneg (m+1) p K S T N Cs _ hS.le hT.le
    (gradientMoserPower_nonneg p χ hp hχ.le j)
  have hFgeom (j) : F j ≤ Cbar*B^j := exteriorStepFactor_moser_le (m+1) p K S T N Cs χ hp hS.le hT.le hχ.le j
  have hrec (j) : E (j+1) ≤ (C*B^j*E j)^χ := by
    obtain ⟨hm,hb⟩ := hStep (gradientMoserPower p χ j) (gradientMoserPower_nonneg p χ hp hχ.le j) (hMom j)
    obtain ⟨hnext,hbound⟩ := exterior_normalized_moment_step hq0 hqtop A p ε L
      (gradientMoserPower p χ j) (F j*I j) hA hp hε hε1 hL hχ.le
        (gradientMoserPower_nonneg p χ hp hχ.le j) hQ hm hb
    rw [hpower j] at hnext hbound
    have hlow : I (j+1) ≤ ∫ x,1+exteriorNormalizedPowerSize (A+2) p ε L
        (gradientMoserPower p χ (j+1)) (Q x)
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := by
      apply integral_mono_ae (hMom (j+1)) hnext
      exact Eventually.of_forall fun x => by linarith
    have hnew : E (j+1) ≤ μ0+1+Kg*(μ0+(F j*I j)^χ) := by
      change μ0+1+I (j+1) ≤ μ0+1+Kg*(μ0+(F j*I j)^χ)
      exact add_le_add le_rfl (hlow.trans hbound)
    exact energy_to_moser_recurrence μ0 Kg Cbar B χ (E j) (E (j+1)) (I j) (F j) j
      hμ0 hKg hCbar hB hχ.le (hEbase j) (hI0 j) (hIE j) (hF0 j) (hFgeom j) hnew
  exact ⟨W,hW,hMom,hE1,hrec⟩

end WeightedCalderon.Extension
