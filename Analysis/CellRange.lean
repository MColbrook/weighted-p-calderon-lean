module

public import CellBasis

/-!
# Constructive range of the actual periodic Wolff cell

This continues Proposition 3.1 with the two exact weighted moments in
equation (nc-3.3). The right inverse below is built from definite integrals
and the actual wave. Its moment-free form solves the ODE on the real line;
the zero-moment conditions make it periodic. Orthogonal normalization and
the slow-variable transport system are separate subsequent steps.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff
open intervalIntegral

noncomputable section

def cellMomentAmplitude (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * wave p hp s * F s

def cellMomentPhase (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..profilePeriod p, cellWeight p hp s * waveSlope p hp s * F s

def cellForcingFirst (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / (p - 1)) * (cellWeight p hp s * waveSlope p hp s * F s)

def cellForcingSecond (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / (p - 1)) * (cellWeight p hp s * wave p hp s * F s)

/-- The literal unnormalized variation-of-constants inverse from the source. -/
def cellParticular (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  Cell.primitive (cellForcingFirst p hp F) s * wave p hp s +
    Cell.primitive (cellForcingSecond p hp F) s * waveSlope p hp s

theorem cellForcingFirst_contDiff (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cellForcingFirst p hp F) :=
  contDiff_const.mul (((cellWeight_contDiff p hp).mul (waveSlope_contDiff p hp)).mul hF)

theorem cellForcingSecond_contDiff (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cellForcingSecond p hp F) :=
  contDiff_const.mul (((cellWeight_contDiff p hp).mul (wave_contDiff p hp)).mul hF)

theorem cellParticular_contDiff (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cellParticular p hp F) := by
  have h₁ := Cell.primitive_contDiff _ (cellForcingFirst_contDiff p hp F hF)
  have h₂ := Cell.primitive_contDiff _ (cellForcingSecond_contDiff p hp F hF)
  exact (h₁.mul (wave_contDiff p hp)).add (h₂.mul (waveSlope_contDiff p hp))

/-- The source weighted Wronskian gives the exact inverse denominator. -/
theorem cell_inverse_wronskian (p : ℝ) (hp : 1 < p) (s : ℝ) :
    cellWeight p hp s / (p - 1) =
      -(1 / (cellB22 p hp s * Cell.wronskian (wave p hp) (waveSlope p hp)
        (waveSlope p hp) (deriv (waveSlope p hp)) s)) := by
  have hW : Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
      (deriv (waveSlope p hp)) s ≠ 0 := by
    simpa only [Cell.wronskian, cellWronskian, pow_two] using (cellWronskian_neg p hp s).ne
  have hAW := mul_ne_zero (cellB22_pos p hp s).ne' hW
  have hcross : cellWeight p hp s * (cellB22 p hp s *
      Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
        (deriv (waveSlope p hp)) s) = -(p - 1) := by
    simpa only [Cell.wronskian, cellWronskian, pow_two, mul_assoc] using
      cell_weighted_wronskian p hp s
  rw [← neg_div]
  apply (div_eq_div_iff (sub_pos.mpr hp).ne' hAW).mpr
  simpa only [neg_one_mul] using hcross

theorem cellForcingFirst_eq (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (s : ℝ) :
    cellForcingFirst p hp F s = -(waveSlope p hp s * F s) /
      (cellB22 p hp s * Cell.wronskian (wave p hp) (waveSlope p hp)
        (waveSlope p hp) (deriv (waveSlope p hp)) s) := by
  unfold cellForcingFirst
  calc
    _ = (cellWeight p hp s / (p - 1)) * (waveSlope p hp s * F s) := by ring
    _ = _ := by rw [cell_inverse_wronskian]; ring

theorem cellForcingSecond_eq (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (s : ℝ) :
    cellForcingSecond p hp F s = wave p hp s * F s /
      (cellB22 p hp s * Cell.wronskian (wave p hp) (waveSlope p hp)
        (waveSlope p hp) (deriv (waveSlope p hp)) s) := by
  unfold cellForcingSecond
  calc
    _ = -(cellWeight p hp s / (p - 1)) * (wave p hp s * F s) := by ring
    _ = _ := by rw [cell_inverse_wronskian]; ring

/-- The constructed function solves the actual ODE for every smooth forcing,
before imposing period moments or choosing a kernel normalization. -/
theorem cellParticular_solves (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) : ∀ s, cellOperator p hp (cellParticular p hp F) s = F s := by
  have hz : Differentiable ℝ (waveSlope p hp) :=
    (waveSlope_contDiff p hp).differentiable (by simp)
  have hz' : Differentiable ℝ (deriv (waveSlope p hp)) :=
    (contDiff_infty_iff_deriv.mp (waveSlope_contDiff p hp)).2.differentiable (by simp)
  have hW (s : ℝ) : Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
      (deriv (waveSlope p hp)) s ≠ 0 := by
    simpa only [Cell.wronskian, cellWronskian, pow_two] using (cellWronskian_neg p hp s).ne
  have hc₁ (s : ℝ) : HasDerivAt (Cell.primitive (cellForcingFirst p hp F))
      (-(waveSlope p hp s * F s) / (cellB22 p hp s *
        Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
          (deriv (waveSlope p hp)) s)) s := by
    rw [← cellForcingFirst_eq p hp F s]
    exact Cell.primitive_hasDerivAt _ (cellForcingFirst_contDiff p hp F hF).continuous s
  have hc₂ (s : ℝ) : HasDerivAt (Cell.primitive (cellForcingSecond p hp F))
      (wave p hp s * F s / (cellB22 p hp s *
        Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
          (deriv (waveSlope p hp)) s)) s := by
    rw [← cellForcingSecond_eq p hp F s]
    exact Cell.primitive_hasDerivAt _ (cellForcingSecond_contDiff p hp F hF).continuous s
  have hscalar := Cell.variation_of_constants_solves
    (cellB22 p hp)
    (fun s => p * cellB12 p hp s + deriv (cellB22 p hp) s)
    (fun s => (p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s) F
    (wave p hp) (waveSlope p hp) (deriv (waveSlope p hp))
    (waveSlope p hp) (deriv (waveSlope p hp)) (deriv (deriv (waveSlope p hp)))
    (Cell.primitive (cellForcingFirst p hp F)) (Cell.primitive (cellForcingSecond p hp F))
    (wave_hasDerivAt p hp) (fun s => (hz s).hasDerivAt)
    (fun s => (hz s).hasDerivAt) (fun s => (hz' s).hasDerivAt)
    (wave_expanded_cell_ode p hp) (waveSlope_expanded_cell_ode p hp)
    (fun s => (cellB22_pos p hp s).ne') hW hc₁ hc₂
  have hv := cellParticular_contDiff p hp F hF
  intro s
  rw [cellOperator_expanded p hp _ s (hv.differentiable (by simp) s)
    ((contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp) s)]
  exact hscalar s

/-- Zero weighted moments make the particular solution genuinely periodic. -/
theorem cellParticular_periodic (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p))
    (hm₁ : cellMomentAmplitude p hp F = 0) (hm₂ : cellMomentPhase p hp F = 0) :
    Function.Periodic (cellParticular p hp F) (profilePeriod p) := by
  have hg₁ : Function.Periodic (cellForcingFirst p hp F) (profilePeriod p) := by
    intro s
    dsimp [cellForcingFirst]
    rw [cellWeight_periodic p hp s, waveSlope_periodic p hp s, hFp s]
  have hg₂ : Function.Periodic (cellForcingSecond p hp F) (profilePeriod p) := by
    intro s
    dsimp [cellForcingSecond]
    rw [cellWeight_periodic p hp s, wave_periodic p hp s, hFp s]
  have hmean₁ : (∫ s in (0 : ℝ)..profilePeriod p, cellForcingFirst p hp F s) = 0 := by
    simp only [cellForcingFirst, intervalIntegral.integral_const_mul]
    change (1 / (p - 1)) * cellMomentPhase p hp F = 0
    rw [hm₂, mul_zero]
  have hmean₂ : (∫ s in (0 : ℝ)..profilePeriod p, cellForcingSecond p hp F s) = 0 := by
    simp only [cellForcingSecond, intervalIntegral.integral_const_mul]
    change -(1 / (p - 1)) * cellMomentAmplitude p hp F = 0
    rw [hm₁, mul_zero]
  have hc₁ := (Cell.primitive_periodic_iff _ _
    (cellForcingFirst_contDiff p hp F hF).continuous hg₁).mpr hmean₁
  have hc₂ := (Cell.primitive_periodic_iff _ _
    (cellForcingSecond_contDiff p hp F hF).continuous hg₂).mpr hmean₂
  intro s
  dsimp only [cellParticular]
  rw [hc₁ s, hc₂ s, wave_periodic p hp s, waveSlope_periodic p hp s]

/-- The sufficient range implication uses the explicit smooth periodic inverse. -/
theorem cell_range_of_moments (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p))
    (hm₁ : cellMomentAmplitude p hp F = 0) (hm₂ : cellMomentPhase p hp F = 0) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v (profilePeriod p) ∧
      ∀ s, cellOperator p hp v s = F s :=
  ⟨cellParticular p hp F, cellParticular_contDiff p hp F hF,
    cellParticular_periodic p hp F hF hFp hm₁ hm₂, cellParticular_solves p hp F hF⟩

/-- Necessity uses actual derivatives of the periodic solution and its
variation-of-constants coordinates, then the fundamental theorem of calculus. -/
theorem cell_moments_of_range (p : ℝ) (hp : 1 < p) (F v : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ v)
    (hvp : Function.Periodic v (profilePeriod p))
    (hLv : ∀ s, cellOperator p hp v s = F s) :
    cellMomentAmplitude p hp F = 0 ∧ cellMomentPhase p hp F = 0 := by
  have hz : Differentiable ℝ (waveSlope p hp) :=
    (waveSlope_contDiff p hp).differentiable (by simp)
  have hz' : Differentiable ℝ (deriv (waveSlope p hp)) :=
    (contDiff_infty_iff_deriv.mp (waveSlope_contDiff p hp)).2.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hvd' : Differentiable ℝ (deriv v) :=
    (contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp)
  have hW (s : ℝ) : Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
      (deriv (waveSlope p hp)) s ≠ 0 := by
    simpa only [Cell.wronskian, cellWronskian, pow_two] using (cellWronskian_neg p hp s).ne
  have hexp (s : ℝ) : cellB22 p hp s * deriv (deriv v) s +
      (p * cellB12 p hp s + deriv (cellB22 p hp) s) * deriv v s +
      ((p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s) * v s = F s := by
    rw [← cellOperator_expanded p hp v s (hvd s) (hvd' s)]
    exact hLv s
  have hmeans := Cell.periodic_solution_moments
    (cellB22 p hp)
    (fun s => p * cellB12 p hp s + deriv (cellB22 p hp) s)
    (fun s => (p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s) F
    (wave p hp) (waveSlope p hp) (deriv (waveSlope p hp))
    (waveSlope p hp) (deriv (waveSlope p hp)) (deriv (deriv (waveSlope p hp)))
    v (deriv v) (deriv (deriv v)) (profilePeriod p)
    (cellB22_contDiff p hp).continuous hF.continuous
    (wave_hasDerivAt p hp) (fun s => (hz s).hasDerivAt)
    (fun s => (hz s).hasDerivAt) (fun s => (hz' s).hasDerivAt)
    (fun s => (hvd s).hasDerivAt) (fun s => (hvd' s).hasDerivAt)
    (wave_expanded_cell_ode p hp) (waveSlope_expanded_cell_ode p hp) hexp
    (fun s => (cellB22_pos p hp s).ne') hW
    (wave_periodic p hp) (waveSlope_periodic p hp) (waveSlope_periodic p hp)
    (Cell.deriv_periodic_of_periodic _ _ (waveSlope_periodic p hp))
    hvp (Cell.deriv_periodic_of_periodic _ _ hvp)
  have hm₁ : (∫ s in (0 : ℝ)..profilePeriod p, cellForcingFirst p hp F s) = 0 := by
    simpa only [cellForcingFirst_eq] using hmeans.1
  have hm₂ : (∫ s in (0 : ℝ)..profilePeriod p, cellForcingSecond p hp F s) = 0 := by
    simpa only [cellForcingSecond_eq] using hmeans.2
  have hk : 1 / (p - 1) ≠ 0 := one_div_ne_zero (sub_pos.mpr hp).ne'
  constructor
  · have heq : -(1 / (p - 1)) * cellMomentAmplitude p hp F = 0 := by
      simpa only [cellForcingSecond, intervalIntegral.integral_const_mul,
        cellMomentAmplitude] using hm₂
    exact (mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hk)
  · have heq : (1 / (p - 1)) * cellMomentPhase p hp F = 0 := by
      simpa only [cellForcingFirst, intervalIntegral.integral_const_mul,
        cellMomentPhase] using hm₁
    exact (mul_eq_zero.mp heq).resolve_left hk

/-- The exact smooth periodic range assertion in Proposition 3.1, with the
literal cell operator, wave, integrating factor, and both source moments. -/
theorem cell_range_iff_moments (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFp : Function.Periodic F (profilePeriod p)) :
    (∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v (profilePeriod p) ∧
      ∀ s, cellOperator p hp v s = F s) ↔
      cellMomentAmplitude p hp F = 0 ∧ cellMomentPhase p hp F = 0 := by
  constructor
  · rintro ⟨v, hv, hvp, hLv⟩
    exact cell_moments_of_range p hp F v hF hv hvp hLv
  · rintro ⟨hm₁, hm₂⟩
    exact cell_range_of_moments p hp F hF hFp hm₁ hm₂

end

end WeightedCalderon.Profile
