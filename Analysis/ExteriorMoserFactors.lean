module
public import SourceExteriorUncappedStep
public import GradientMoserPowers

/-! True geometric budgets for the actual global exterior Sobolev STEP.
The literal factor has at most cubic geometric growth along the genuine
all-p Moser exponents. The outside bound is chosen before the iteration
index and both original regularizations. This is finite real algebra on
proved factors, not a supplied energy recurrence or infinite bound.
Reuse Analytic AI's exact power sequence/chain factor and Mathlib kernel
ordered algebra; new source-factor assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

 def exteriorMoserStepBound (n : ℕ) (p K S T N C : ℝ) : ℝ :=
    ((n : ℝ)^2*C^2*N^2/(min 1 (p-1))^2)*
      (2*(max 1 (p/2)+2+cappedIterationBaseExponent p)^2+4*T*((n : ℝ)*K^2+1))*
      (1+(n : ℝ)^2*(2*cappedIterationBaseExponent p+2*S*((n : ℝ)*K^2+1)))+1

 theorem exteriorMoserStepBound_one_le (n : ℕ) (p K S T N C : ℝ)
    (hp : 1 < p) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    1 ≤ exteriorMoserStepBound n p K S T N C := by
  have hβ := cappedIterationBaseExponent_pos p hp
  unfold exteriorMoserStepBound
  apply le_add_of_nonneg_left
  positivity

 theorem exteriorStepFactor_moser_le (n : ℕ) (p K S T N C χ : ℝ)
    (hp : 1 < p) (hS : 0 ≤ S) (hT : 0 ≤ T) (hχ : 1 ≤ χ) (j : ℕ) :
    exteriorStepFactor n p K S T N C (gradientMoserPower p χ j) ≤
      exteriorMoserStepBound n p K S T N C*(χ^3)^j := by
  let A := (n : ℝ)*K^2
  let β := cappedIterationBaseExponent p
  let F := max 1 (p/2)+2+β
  let X := χ^j
  let P := ((n : ℝ)^2*C^2*N^2)/(min 1 (p-1))^2
  let B1 := 2*F^2+4*T*(A+1)
  let B2 := 1+(n : ℝ)^2*(2*β+2*S*(A+1))
  have hA : 0 ≤ A := by dsimp only [A];positivity
  have hβ : 0 < β := cappedIterationBaseExponent_pos p hp
  have hX : 1 ≤ X := one_le_pow₀ hχ
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hX2 : 1 ≤ X^2 := one_le_pow₀ hX
  have hF : 0 ≤ F := by dsimp only [F];have hh := le_max_left (1 : ℝ) (p/2);linarith
  have hPower := cappedPowerFactor_moser_le p χ hp hχ j
  change cappedPowerFactor p (gradientMoserPower p χ j) ≤ F*X at hPower
  have hcp : 0 ≤ cappedPowerFactor p (gradientMoserPower p χ j) := by
    have hr := gradientMoserPower_nonneg p χ hp hχ j
    unfold cappedPowerFactor
    have hh := le_max_left (1 : ℝ) (p/2)
    linarith
  have hsq := pow_le_pow_left₀ hcp hPower 2
  rw [mul_pow] at hsq
  have hTail : 0 ≤ 4*T*(A+1) := by positivity
  have hBase := mul_le_mul_of_nonneg_left hX2 hTail
  have hFirst : 2*(cappedPowerFactor p (gradientMoserPower p χ j))^2+4*T*(A+1) ≤ B1*X^2 := by
    dsimp only [B1]
    nlinarith only [hsq,hBase]
  have hR : gradientMoserPower p χ j ≤ 2*β*X := by
    have hh := gradientMoserPower_add_base p χ j
    change gradientMoserPower p χ j+2*β=2*β*X at hh
    linarith
  have hR' := mul_le_mul_of_nonneg_left hR (sq_nonneg (n : ℝ))
  have hConst : 0 ≤ 1+(n : ℝ)^2*(2*S*(A+1)) := by positivity
  have hBase' := mul_le_mul_of_nonneg_left hX hConst
  have hSecond : 1+(n : ℝ)^2*(gradientMoserPower p χ j+2*S*(A+1)) ≤ B2*X := by
    dsimp only [B2]
    nlinarith only [hR',hBase']
  have hFirst0 : 0 ≤ B1*X^2 := by dsimp only [B1];positivity
  have hSecond0 : 0 ≤ 1+(n : ℝ)^2*(gradientMoserPower p χ j+2*S*(A+1)) := by
    have hr := gradientMoserPower_nonneg p χ hp hχ j
    positivity
  have hProduct := mul_le_mul hFirst hSecond hSecond0 hFirst0
  have hP : 0 ≤ P := by dsimp only [P];positivity
  have hProduct' := mul_le_mul_of_nonneg_left hProduct hP
  have hLast : P*B1*B2*X^3 ≤ (P*B1*B2+1)*X^3 := by
    have hh : 0 ≤ X^3 := pow_nonneg hX0 _
    nlinarith only [hh]
  calc
    exteriorStepFactor n p K S T N C (gradientMoserPower p χ j)=
        P*((2*(cappedPowerFactor p (gradientMoserPower p χ j))^2+4*T*(A+1))*
          (1+(n : ℝ)^2*(gradientMoserPower p χ j+2*S*(A+1)))) := by
      dsimp only [exteriorStepFactor,P,A]
      ring
    _ ≤ P*((B1*X^2)*(B2*X)) := hProduct'
    _ = P*B1*B2*X^3 := by ring
    _ ≤ (P*B1*B2+1)*X^3 := hLast
    _ = _ := by
      have he : X^3=(χ^3)^j := by dsimp only [X];rw [← pow_mul,← pow_mul];congr 1;omega
      rw [he]
      rfl

end WeightedCalderon.Extension
