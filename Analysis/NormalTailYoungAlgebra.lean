module

public import NativeNormalStripEnergyEstimate

/-! Exact real Young absorption for the retained lower-tail trace moments.
The true strip measure and its square root remain literal. A displayed
pair of actual trace-moment bounds gives quarter absorption with explicit
coefficients; no numerical oracle or energy estimate is assumed.
Codex AI; reuse attributed Mathlib real squares,
sqrt and finite algebra. Source/cap-uniform coefficient specialization
and final De Giorgi argument remain separate.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem real_sqrt_measure_young (d c v x : ℝ) (hd : 0 < d) (hv : 0 ≤ v) :
    c*Real.sqrt v*x ≤ d*x^2/4+c^2*v/d := by
  have hs := sq_nonneg (d*x-2*c*Real.sqrt v)
  have hsq := Real.sq_sqrt hv
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    d*(c*Real.sqrt v*x) ≤ d*(d*x^2/4)+c^2*v := by nlinarith only [hs,hsq]
    _=d*(d*x^2/4+c^2*v/d) := by field_simp <;> ring

theorem normal_reference_tail_quarter_absorption
    (α σ m CP CR K H v x M1 M2 : ℝ)
    (hα : 0 < α) (hσ : 0 < σ) (hm : 0 ≤ m)
    (hCP : 0 ≤ CP) (hCR : 0 ≤ CR) (hK : 0 ≤ K) (hH : 0 ≤ H) (hv : 0 ≤ v)
    (hM1 : M1 ≤ Real.sqrt v*x+H*K*v)
    (hM2 : M2 ≤ Real.sqrt v*x+2*H*K*v) :
    m*(CR*M2+2*CP*K*M1) ≤
      (α*σ)/4*x^2+(m*(CR+2*CP*K))^2*v/(α*σ)+2*m*H*K*(CR+CP*K)*v := by
  have h1 := mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 2*CP*K)
  have h2 := mul_le_mul_of_nonneg_left hM2 hCR
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hm
  have hy := real_sqrt_measure_young (α*σ) (m*(CR+2*CP*K)) v x (mul_pos hα hσ) hv
  calc
    _ ≤ m*(CR*(Real.sqrt v*x+2*H*K*v)+2*CP*K*(Real.sqrt v*x+H*K*v)) := h3
    _=(m*(CR+2*CP*K))*Real.sqrt v*x+2*m*H*K*(CR+CP*K)*v := by ring
    _ ≤ _ := by nlinarith only [hy]

end WeightedCalderon.CriticalRegularity
