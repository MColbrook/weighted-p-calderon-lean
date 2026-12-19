module
public import ExteriorNormalizedGrowth
public import LpSquaredMoment

/-! True actual next-moment construction for the global gated Sobolev STEP.
The literal vector Lq norm yields the genuine gated-size q/2 moment,
then the proved high/low growth constructs the next full-domain moment.
All Bochner integrability and exact norm-power identities are discharged.
No unknown gradient band or infinite iteration conclusion is supplied.
Reuse Analytic AI's proved real Lp moment formula and constitutive growth;
new actual exterior-moment assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 theorem exterior_normalized_gated_moment {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {q : ENNReal} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    (A B p ε L r D : ℝ) (hB : 0 < B) (hε : 0 < ε) (hL : 0 < L)
    (G : α → Space n)
    (hm : MemLp (fun x => nativeExteriorFlux A (exteriorNormalizedPowerMap B p ε L r) (G x)) q μ)
    (hb : (eLpNorm (fun x => nativeExteriorFlux A (exteriorNormalizedPowerMap B p ε L r) (G x)) q μ).toReal^2 ≤ D) :
    Integrable (fun x => ((nativeExteriorGate A (G x))^2*
      exteriorNormalizedPowerSize B p ε L r (G x))^(q.toReal/2)) μ ∧
    (∫ x,((nativeExteriorGate A (G x))^2*
      exteriorNormalizedPowerSize B p ε L r (G x))^(q.toReal/2) ∂μ) ≤ D^(q.toReal/2) := by
  let f := fun x => nativeExteriorFlux A (exteriorNormalizedPowerMap B p ε L r) (G x)
  obtain ⟨hi,hbound⟩ := integral_norm_rpow_le_of_sq_eLpNorm_le μ hq0 hqtop hm D hb
  have heq : (fun x => ‖f x‖^q.toReal)=ᵐ[μ]
      fun x => ((nativeExteriorGate A (G x))^2*
        exteriorNormalizedPowerSize B p ε L r (G x))^(q.toReal/2) := by
    apply Eventually.of_forall
    intro x
    have hs : ‖f x‖^2=(nativeExteriorGate A (G x))^2*
        exteriorNormalizedPowerSize B p ε L r (G x) := by
      dsimp only [f,nativeExteriorFlux]
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        exteriorNormalizedPowerMap_norm_sq B p ε L r hB hε hL]
    change ‖f x‖^q.toReal=((nativeExteriorGate A (G x))^2*
      exteriorNormalizedPowerSize B p ε L r (G x))^(q.toReal/2)
    rw [← hs,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  exact ⟨hi.congr heq,(integral_congr_ae heq).symm.trans_le hbound⟩

 theorem exterior_normalized_moment_step {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ENNReal} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    (A p ε L r D : ℝ) (hA : 0 ≤ A) (hp : 1 < p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L) (hχ : 1 ≤ q.toReal/2) (hr : 0 ≤ r)
    {G : α → Space n} (hG : AEStronglyMeasurable G μ)
    (hm : MemLp (fun x => nativeExteriorFlux A
      (exteriorNormalizedPowerMap (A+2) p ε L r) (G x)) q μ)
    (hb : (eLpNorm (fun x => nativeExteriorFlux A
      (exteriorNormalizedPowerMap (A+2) p ε L r) (G x)) q μ).toReal^2 ≤ D) :
    Integrable (fun x => 1+exteriorNormalizedPowerSize (A+2) p ε L
      (nextCappedTestPower p (q.toReal/2) r) (G x)) μ ∧
    (∫ x,1+exteriorNormalizedPowerSize (A+2) p ε L
      (nextCappedTestPower p (q.toReal/2) r) (G x) ∂μ) ≤
      exteriorPowerGrowthConstant A p (q.toReal/2)*(μ.real univ+D^(q.toReal/2)) := by
  obtain ⟨hi,hbound⟩ := exterior_normalized_gated_moment μ hq0 hqtop A (A+2) p ε L r D
    (by linarith) hε (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL) G hm hb
  obtain ⟨hnext,hnextbound⟩ := exterior_normalized_next_integral_bound A p ε L (q.toReal/2) r
    hA hp hε hε1 hL hχ hr hG hi
  have hC : 0 ≤ exteriorPowerGrowthConstant A p (q.toReal/2) := by
    have hc := cappedIterationLowerConstant_pos p
    unfold exteriorPowerGrowthConstant
    positivity
  exact ⟨hnext,hnextbound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound) hC)⟩

end WeightedCalderon.Extension
