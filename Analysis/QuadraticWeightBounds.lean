module

public import QuadraticPhase

/-! Exact exponential weight bounds for returning from T_h to P_h. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def quadraticWeightCost (K L : ℝ) : ℝ := Real.exp (K * L ^ 2 / 2)

theorem quadraticWeightCost_pos (K L : ℝ) : 0 < quadraticWeightCost K L :=
  Real.exp_pos _

theorem quadraticPhase_nonpos (K : ℝ) (hK : 0 ≤ K) (a : Fin n) (x : Space n) :
    quadraticPhase K a x ≤ 0 := by
  unfold quadraticPhase
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem quadraticWeight_bound (K : ℝ) (hK : 0 ≤ K) (a : Fin n) (x : Space n) :
    |Real.exp (quadraticPhase K a x)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  simpa only [Real.exp_zero] using
    Real.exp_le_exp.mpr (quadraticPhase_nonpos K hK a x)

theorem quadraticInverseWeight_bound (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (a : Fin n) (hslab : ∀ x ∈ Ω, |x a| ≤ L) :
    ∀ x ∈ Ω, |Real.exp (-quadraticPhase K a x)| ≤ quadraticWeightCost K L := by
  intro x hx
  have hxsq : (waveCoordinate a x) ^ 2 ≤ L ^ 2 := by
    have hs := (sq_le_sq₀ (abs_nonneg (x a)) hL).mpr (hslab x hx)
    simpa only [sq_abs, waveCoordinate_apply] using! hs
  have hm := mul_le_mul_of_nonneg_left hxsq hK
  have hphase : -quadraticPhase K a x ≤ K * L ^ 2 / 2 := by
    unfold quadraticPhase
    nlinarith only [hm]
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr hphase


end

end WeightedCalderon.CompactTest
