module
public import ExteriorRelativeDensity
public import ExteriorWeightedH10

/-! True derivative budget for the gated weighted half-power Sobolev map.
The smooth gate derivative squared is controlled by its first derivative,
whose positive radial term is retained in the actual test energy. This
avoids division by the vanishing gate. The true weighted-map derivative
bound, exact norm-square identity and Hilbert two-term estimate produce
constants independent of every original and TEST cap. No unknown range,
classical Hessian or Sobolev-gradient certificate is supplied.
Reuse attributed actual weighted constitutive calculus and smooth gate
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

 theorem nativeExteriorGate_sq_le {n : ℕ} (A : ℝ) (a : Space n) :
    (nativeExteriorGate A a)^2 ≤ nativeExteriorGate A a := by
  have h0 := nativeExteriorGate_nonneg A a
  have h1 := nativeExteriorGate_le_one A a
  nlinarith only [h0,h1]

 theorem nativeExteriorPowerRank_slope_lower {n : ℕ}
    (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ) (a : Space n) :
    2*deriv Real.smoothTransition (‖a‖^2-A)*cappedGradientBase 1 τ a^(r/2) ≤
      nativeExteriorPowerRank A r τ a := by
  have hg := nativeExteriorGate_nonneg A a
  have hb := cappedGradientBase_pos 1 τ (by norm_num) hτ a
  have hrest : 0 ≤ nativeExteriorGate A a*(cappedGradientBase 1 τ a^(r/2)*r*τ^2/
      ((τ+‖a‖^2)^2*cappedGradientBase 1 τ a)) := by positivity
  unfold nativeExteriorPowerRank
  linarith only [hrest]

 theorem nativeExterior_slope_sq_norm_bound {n : ℕ}
    (D : ℝ) (hD : 0 < D)
    (hd : ∀ t : ℝ,0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ D)
    (A r τ : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hτ : 0 < τ) (a : Space n) :
    2*(deriv Real.smoothTransition (‖a‖^2-A))^2*cappedGradientBase 1 τ a^(r/2)*‖a‖^2 ≤
      D*(A+1)*nativeExteriorPowerRank A r τ a := by
  let d := deriv Real.smoothTransition (‖a‖^2-A)
  let w := cappedGradientBase 1 τ a^(r/2)
  let β := nativeExteriorPowerRank A r τ a
  have hd0 : 0 ≤ d := (hd _).1
  have hdD : d ≤ D := (hd _).2
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) _).le
  have hβ : 0 ≤ β := nativeExteriorPowerRank_nonneg A r τ hr hτ a
  by_cases hq : ‖a‖^2 ≤ A+1
  · have hs : d^2 ≤ D*d := by nlinarith only [mul_le_mul_of_nonneg_right hdD hd0]
    have hmain : d^2*w*‖a‖^2 ≤ D*(A+1)*d*w := by
      calc
        _ ≤ D*d*w*‖a‖^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs hw) (sq_nonneg _)
        _ ≤ D*d*w*(A+1) := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = _ := by ring
    have hlower : 2*d*w ≤ β := nativeExteriorPowerRank_slope_lower A r τ hr hτ a
    have hm := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ D*(A+1))
    change 2*d^2*w*‖a‖^2 ≤ D*(A+1)*β
    nlinarith only [hmain,hm]
  · have hz : d=0 := smoothTransition_deriv_zero_outside (Or.inr (by linarith))
    change 2*d^2*w*‖a‖^2 ≤ D*(A+1)*β
    rw [hz]
    nlinarith only [mul_nonneg (mul_nonneg hD.le (by linarith : 0 ≤ A+1)) hβ]

 theorem exterior_weighted_power_fderiv_norm_sq_le {n : ℕ}
    (D : ℝ) (hD : 0 < D)
    (hd : ∀ t : ℝ,0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ D)
    (p ε L A r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hτ : 0 < τ) (a v : Space n) :
    ‖fderiv ℝ (nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ : Space n → Space n)) a v‖^2 ≤
      2*(cappedPowerFactor p r)^2*(cappedGradientBase ε L a^((p-2)/2))*
        nativeExteriorPowerWeight A r τ a*‖v‖^2+
      4*D*(A+1)*(cappedGradientBase ε L a^((p-2)/2))*
        nativeExteriorPowerRank A r τ a*⟪a,v⟫_ℝ ^ 2 := by
  let J := (cappedWeightedPowerMap p ε L r τ : Space n → Space n)
  let d := deriv Real.smoothTransition (‖a‖^2-A)
  let g := nativeExteriorGate A a
  let ρ := cappedGradientBase ε L a^((p-2)/2)
  let w := cappedGradientBase 1 τ a^(r/2)
  let α := nativeExteriorPowerWeight A r τ a
  let β := nativeExteriorPowerRank A r τ a
  let X := (2*d*⟪a,v⟫_ℝ) • J a
  let Y := g • cappedWeightedPowerTensor p ε L r τ a v
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) _
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos (cappedGradientBase_pos 1 τ (by norm_num) hτ a) _).le
  have hg : 0 ≤ g := nativeExteriorGate_nonneg A a
  have hJ : ContDiff ℝ 1 J := (cappedWeightedPowerMap_contDiff p ε L r τ hε hL hτ).of_le (by simp)
  have hdiff : fderiv ℝ (nativeExteriorFlux A J) a v=X+Y := by
    rw [nativeExteriorFlux_fderiv_apply A J hJ a v,
      (hasFDerivAt_cappedWeightedPowerMap p ε L r τ hε hL hτ a).fderiv]
  have hXeq : ‖X‖^2=4*d^2*ρ*w*‖a‖^2*⟪a,v⟫_ℝ ^ 2 := by
    simp only [X,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,J,
      cappedWeightedPowerMap_norm_sq p ε L r τ hε hL hτ a]
    dsimp only [ρ,w]
    ring
  have hX : ‖X‖^2 ≤ 2*D*(A+1)*ρ*β*⟪a,v⟫_ℝ ^ 2 := by
    have hs := nativeExterior_slope_sq_norm_bound D hD hd A r τ hA hr hτ a
    have hm := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*ρ*⟪a,v⟫_ℝ ^ 2)
    rw [hXeq]
    convert! hm using 1 <;> (try dsimp only [d,ρ,w,β]) <;> ring
  have hY : ‖Y‖^2 ≤ (cappedPowerFactor p r)^2*ρ*α*‖v‖^2 := by
    have hTensor := cappedWeightedPowerTensor_norm_sq_le p ε L r τ hp hε hL hr hτ a v
    have h1 := mul_le_mul_of_nonneg_left hTensor (sq_nonneg g)
    have h2 := mul_le_mul_of_nonneg_right (nativeExteriorGate_sq_le A a)
      (by positivity : 0 ≤ (cappedPowerFactor p r)^2*ρ*w*‖v‖^2)
    have ht := h1.trans h2
    simp only [Y,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    convert! ht using 1 <;> (try dsimp only [α,nativeExteriorPowerWeight,g,ρ,w]) <;> ring
  have hnorm : ‖X+Y‖^2 ≤ 2*‖X‖^2+2*‖Y‖^2 := by
    have hsum := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
    nlinarith only [hsum,sq_nonneg (‖X‖-‖Y‖)]
  have hb := hnorm.trans (add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 2)))
  rw [hdiff]
  exact hb.trans_eq (by dsimp only [ρ,α,β];ring)

end WeightedCalderon.Extension
