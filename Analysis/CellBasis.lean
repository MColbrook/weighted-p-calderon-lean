module

public import ProfileCell
public import CellOperator

/-!
# The actual two-dimensional Wolff cell kernel

This verifies the kernel assertion in Proposition 3.1 of the manuscript.
The two functions are the genuinely constructed Wolff profile and its first
derivative. Their homogeneous equations and nonzero Wronskian were proved
from the nonlinear profile ODE, and the general scalar ODE theorem derives
the spanning property. None of those analytic identities is assumed here.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped ContDiff

noncomputable section

/-- Every smooth homogeneous solution of the actual periodic cell equation
is a real linear combination of w and w'. Periodicity of that solution is
then automatic, a slightly stronger statement than the periodic-kernel clause. -/
theorem cell_homogeneous_in_span (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ)
    (hv : ContDiff ℝ ∞ v) (hLv : ∀ s, cellOperator p hp v s = 0) :
    ∃ α β : ℝ, ∀ s, v s = α * wave p hp s + β * waveSlope p hp s := by
  have hz : Differentiable ℝ (waveSlope p hp) :=
    (waveSlope_contDiff p hp).differentiable (by simp)
  have hz' : Differentiable ℝ (deriv (waveSlope p hp)) :=
    (contDiff_infty_iff_deriv.mp (waveSlope_contDiff p hp)).2.differentiable (by simp)
  have hv₀ : Differentiable ℝ v := hv.differentiable (by simp)
  have hv₁ : Differentiable ℝ (deriv v) :=
    (contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp)
  have hW (s : ℝ) :
      Cell.wronskian (wave p hp) (waveSlope p hp) (waveSlope p hp)
        (deriv (waveSlope p hp)) s ≠ 0 := by
    have h := (cellWronskian_neg p hp s).ne
    simpa only [Cell.wronskian, cellWronskian, pow_two] using h
  exact Cell.homogeneous_solution_in_span
    (cellB22 p hp)
    (fun s => p * cellB12 p hp s + deriv (cellB22 p hp) s)
    (fun s => (p - 1) * cellB11 p hp s + deriv (cellB12 p hp) s)
    (wave p hp) (waveSlope p hp) (deriv (waveSlope p hp))
    (waveSlope p hp) (deriv (waveSlope p hp)) (deriv (deriv (waveSlope p hp)))
    v (deriv v) (deriv (deriv v))
    (wave_hasDerivAt p hp) (fun s => (hz s).hasDerivAt)
    (fun s => (hz s).hasDerivAt) (fun s => (hz' s).hasDerivAt)
    (fun s => (hv₀ s).hasDerivAt) (fun s => (hv₁ s).hasDerivAt)
    (wave_expanded_cell_ode p hp) (waveSlope_expanded_cell_ode p hp)
    (fun s => (cellOperator_expanded p hp v s (hv₀ s) (hv₁ s)).symm.trans (hLv s))
    (fun s => (cellB22_pos p hp s).ne') hW

/-- Smoothness of any real amplitude/phase combination. -/
theorem modeCombination_contDiff (p : ℝ) (hp : 1 < p) (α β : ℝ) :
    ContDiff ℝ ∞ (fun s => α * wave p hp s + β * waveSlope p hp s) :=
  (contDiff_const.mul (wave_contDiff p hp)).add
    (contDiff_const.mul (waveSlope_contDiff p hp))

/-- Every combination of the two modes satisfies the actual cell equation. -/
theorem cellOperator_modeCombination (p : ℝ) (hp : 1 < p) (α β s : ℝ) :
    cellOperator p hp (fun t => α * wave p hp t + β * waveSlope p hp t) s = 0 := by
  let v : ℝ → ℝ := fun t => α * wave p hp t + β * waveSlope p hp t
  have hv : ContDiff ℝ ∞ v := modeCombination_contDiff p hp α β
  have hz : Differentiable ℝ (waveSlope p hp) :=
    (waveSlope_contDiff p hp).differentiable (by simp)
  have hz' : Differentiable ℝ (deriv (waveSlope p hp)) :=
    (contDiff_infty_iff_deriv.mp (waveSlope_contDiff p hp)).2.differentiable (by simp)
  have hd₀ (t : ℝ) : HasDerivAt v
      (α * waveSlope p hp t + β * deriv (waveSlope p hp) t) t := by
    exact ((wave_hasDerivAt p hp t).const_mul α).add ((hz t).hasDerivAt.const_mul β)
  have hd₁ (t : ℝ) : HasDerivAt
      (fun r => α * waveSlope p hp r + β * deriv (waveSlope p hp) r)
      (α * deriv (waveSlope p hp) t + β * deriv (deriv (waveSlope p hp)) t) t := by
    exact ((hz t).hasDerivAt.const_mul α).add ((hz' t).hasDerivAt.const_mul β)
  have hdv : deriv v = fun t => α * waveSlope p hp t + β * deriv (waveSlope p hp) t :=
    funext fun t => (hd₀ t).deriv
  have hd₂ : deriv (deriv v) s =
      α * deriv (waveSlope p hp) s + β * deriv (deriv (waveSlope p hp)) s := by
    rw [hdv]
    exact (hd₁ s).deriv
  change cellOperator p hp v s = 0
  rw [cellOperator_expanded p hp v s (hv.differentiable (by simp) s)
    ((contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp) s), hd₂, (hd₀ s).deriv]
  dsimp only [v]
  linear_combination α * wave_expanded_cell_ode p hp s + β * waveSlope_expanded_cell_ode p hp s

/-- The exact smooth cell kernel, in both directions. -/
theorem cell_kernel_iff_span (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ)
    (hv : ContDiff ℝ ∞ v) :
    (∀ s, cellOperator p hp v s = 0) ↔
      ∃ α β : ℝ, ∀ s, v s = α * wave p hp s + β * waveSlope p hp s := by
  constructor
  · exact cell_homogeneous_in_span p hp v hv
  · rintro ⟨α, β, h⟩
    have heq : v = fun s => α * wave p hp s + β * waveSlope p hp s := funext h
    rw [heq]
    exact cellOperator_modeCombination p hp α β

/-- All smooth homogeneous solutions are periodic with the stated period. -/
theorem cell_homogeneous_periodic (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ)
    (hv : ContDiff ℝ ∞ v) (hLv : ∀ s, cellOperator p hp v s = 0) :
    Function.Periodic v (profilePeriod p) := by
  obtain ⟨α, β, h⟩ := cell_homogeneous_in_span p hp v hv hLv
  intro s
  rw [h (s + profilePeriod p), h s, wave_periodic p hp s, waveSlope_periodic p hp s]

end

end WeightedCalderon.Profile
