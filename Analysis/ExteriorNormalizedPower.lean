module
public import ExteriorUncappedGain
public import NormalizedWeightedPower

/-! Actual source-threshold normalization of the global exterior half-power map.
B is a genuine positive constant; the source later uses B=n*K^2+2, so the
entire gate-transition region has normalized size at most one. True Lq
homogeneity cancels the exact B^(r/2) factor. No power-dependent exponential
loss, infinite recurrence, gradient bound or original-cap limit is assumed.
Reuse Analytic AI's proved uncapped map/norm calculus and Mathlib real Lp
homogeneity, Apache-2.0; new arbitrary-B gated assembly Codex AI.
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

 def exteriorNormalizedPowerMap (B p ε L r : ℝ) (a : E) : E :=
    B^(-r/4) • uncappedWeightedPowerMap p ε L r a

 def exteriorNormalizedPowerSize (B p ε L r : ℝ) (a : E) : ℝ :=
    (cappedGradientBase ε L a^((p-2)/2)*‖a‖^2)*((1+‖a‖^2)/B)^(r/2)

 theorem exteriorNormalizedPowerSize_nonneg (B p ε L r : ℝ) (hB : 0 < B)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    0 ≤ exteriorNormalizedPowerSize B p ε L r a := by
  unfold exteriorNormalizedPowerSize
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg
    (cappedGradientBase_pos ε L hε hL a).le _) (sq_nonneg _))
      (Real.rpow_nonneg (by positivity) _)

 theorem exteriorNormalizedPowerMap_norm_sq (B p ε L r : ℝ) (hB : 0 < B)
    (hε : 0 < ε) (hL : 0 < L) (a : E) :
    ‖exteriorNormalizedPowerMap B p ε L r a‖^2=exteriorNormalizedPowerSize B p ε L r a := by
  have hc : 0 < B^(-r/4) := Real.rpow_pos_of_pos hB _
  have hc2 : (B^(-r/4))^2=B^(-r/2) := by
    rw [← Real.rpow_two,← Real.rpow_mul hB.le]
    congr 1
    ring
  rw [exteriorNormalizedPowerMap,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow,
    hc2,uncappedWeightedPowerMap_norm_sq p ε L r hε hL a]
  unfold exteriorNormalizedPowerSize
  rw [Real.div_rpow (by positivity : 0 ≤ 1+‖a‖^2) hB.le,
    div_eq_mul_inv ((1+‖a‖^2)^(r/2)) (B^(r/2)),← Real.rpow_neg hB.le]
  rw [show -r/2=-(r/2) by ring]
  ring

 theorem exteriorNormalizedPowerSize_aestronglyMeasurable (B p ε L r : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hL : 0 < L)
    {G : α → E} (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x => exteriorNormalizedPowerSize B p ε L r (G x)) μ := by
  have hmap : Continuous (exteriorNormalizedPowerMap B p ε L r : E → E) :=
    continuous_const.smul (uncappedWeightedPowerMap_continuous p ε L r hε hL)
  have hh := ((hmap.comp_aestronglyMeasurable hG).norm).pow 2
  apply hh.congr
  exact Eventually.of_forall fun x => exteriorNormalizedPowerMap_norm_sq B p ε L r hB hε hL (G x)

 theorem uncapped_size_eq_exterior_normalized {n : ℕ} {Ω : Set (Space n)}
    (B p ε L r : ℝ) (hB : 0 < B) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    uncappedWeightedPowerSize p ε L r W x=
      B^(r/2)*exteriorNormalizedPowerSize B p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) := by
  have hc : B^(r/2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  unfold uncappedWeightedPowerSize exteriorNormalizedPowerSize cappedConstitutiveWeight
  rw [Real.div_rpow (by positivity : 0 ≤ 1+
    ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖^2) hB.le]
  field_simp [hc]
  <;> ring

 theorem exterior_normalized_gain_of_uncapped_gain {n : ℕ} {Ω : Set (Space n)} {q : ENNReal}
    (B p ε L r : ℝ) (hB : 0 < B) (η : Space n → ℝ)
    (W : WkpSpaceOn n 2 2 Ω) (A : ℝ)
    (hm : MemLp (fun x => η x • uncappedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (SobolevSpace.domainMeasure n Ω))
    (hb : (eLpNorm (fun x => η x • uncappedWeightedPowerMap p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q
        (SobolevSpace.domainMeasure n Ω)).toReal^2 ≤
      A*(∫ x,uncappedWeightedPowerSize p ε L r W x ∂SobolevSpace.domainMeasure n Ω)) :
    MemLp (fun x => η x • exteriorNormalizedPowerMap B p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q (SobolevSpace.domainMeasure n Ω) ∧
    (eLpNorm (fun x => η x • exteriorNormalizedPowerMap B p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) q
        (SobolevSpace.domainMeasure n Ω)).toReal^2 ≤
      A*(∫ x,exteriorNormalizedPowerSize B p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂SobolevSpace.domainMeasure n Ω) := by
  let c := B^(-r/4)
  let f := fun x => η x • uncappedWeightedPowerMap p ε L r
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hc : 0 < c := Real.rpow_pos_of_pos hB _
  have heq : (fun x => η x • exteriorNormalizedPowerMap B p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x))=c • f := by
    funext x
    dsimp [c,f,exteriorNormalizedPowerMap]
    module
  rw [heq]
  refine ⟨hm.const_smul c,?_⟩
  have hnorm : (eLpNorm (c • f) q (SobolevSpace.domainMeasure n Ω)).toReal=
      c*(eLpNorm f q (SobolevSpace.domainMeasure n Ω)).toReal := by
    rw [eLpNorm_const_smul,ENNReal.toReal_mul]
    simp only [enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hc]
  have hc2 : c^2*B^(r/2)=1 := by
    dsimp only [c]
    rw [← Real.rpow_two,← Real.rpow_mul hB.le,← Real.rpow_add hB]
    rw [show -r/4*2+r/2=0 by ring,Real.rpow_zero]
  have hint : (∫ x,uncappedWeightedPowerSize p ε L r W x ∂SobolevSpace.domainMeasure n Ω)=
      B^(r/2)*(∫ x,exteriorNormalizedPowerSize B p ε L r
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂SobolevSpace.domainMeasure n Ω) := by
    simp only [uncapped_size_eq_exterior_normalized B p ε L r hB,integral_const_mul]
  rw [hnorm,mul_pow]
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg c)
  rw [hint] at hh
  exact hh.trans_eq (by rw [show c^2*(A*(B^(r/2)*
    (∫ x,exteriorNormalizedPowerSize B p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂SobolevSpace.domainMeasure n Ω)))=
    (c^2*B^(r/2))*(A*(∫ x,exteriorNormalizedPowerSize B p ε L r
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∂SobolevSpace.domainMeasure n Ω)) by ring,
    hc2,one_mul])

end WeightedCalderon.Extension
