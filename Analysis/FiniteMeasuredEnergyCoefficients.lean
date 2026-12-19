module
public import Proof.CalderonPatch.FiniteAsymptoticCoefficients
import Mathlib.Tactic

/-! Plain real coefficient uniqueness for two finite measured-energy
expansions whose difference decays to every order. This has no native
manifold or DirichletData requirement. Physical source applications must
prove the actual expansions and rapidity; this auxiliary assumes only
the displayed real inequalities and concludes only coefficient equality.
New Codex AI, adapting the attributed BSD-3-Clause
OpenAICalderon finite-power coefficient argument at606ebcb3305a1780744151f8455e6ab81243e8fc. -/
@[expose] public section
namespace WeightedCalderon.BoundaryRapid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem finite_measured_coefficients_eq
    (E₁ E₂ : ℝ → ℝ) (a₁ a₂ : ℕ → ℝ)
    (h₁ : ∀ N : ℕ,0<N → ∃ C : ℝ,∀ h : ℝ,0<h → h≤1 →
      |E₁ h-∑ j ∈ range (N+1),h^j*a₁ j|≤C*h^N)
    (h₂ : ∀ N : ℕ,0<N → ∃ C : ℝ,∀ h : ℝ,0<h → h≤1 →
      |E₂ h-∑ j ∈ range (N+1),h^j*a₂ j|≤C*h^N)
    (hRapid : ∀ N : ℕ,0<N → ∃ C : ℝ,∀ h : ℝ,0<h → h≤1 →
      |E₁ h-E₂ h|≤C*h^N) :
    ∀ k : ℕ,a₁ k=a₂ k := by
  intro k
  let N := k+1
  have hN : 0<N := Nat.succ_pos k
  obtain ⟨C₁,hB₁⟩ := h₁ N hN
  obtain ⟨C₂,hB₂⟩ := h₂ N hN
  obtain ⟨C₃,hB₃⟩ := hRapid N hN
  have hB (h : ℝ) (hh : 0<h) (hh1 : h≤1) :
      |∑ j ∈ range (N+1),h^j*(a₁ j-a₂ j)|≤(C₁+C₃+C₂)*h^N := by
    let A := ∑ j ∈ range (N+1),h^j*a₁ j
    let B := ∑ j ∈ range (N+1),h^j*a₂ j
    have hb₁ : |E₁ h-A|≤C₁*h^N := hB₁ h hh hh1
    have hb₂ : |E₂ h-B|≤C₂*h^N := hB₂ h hh hh1
    have hb₃ : |E₁ h-E₂ h|≤C₃*h^N := hB₃ h hh hh1
    simp only [mul_sub,Finset.sum_sub_distrib]
    change |A-B|≤_
    calc
      _ = |(-(E₁ h-A)+(E₁ h-E₂ h))+(E₂ h-B)| := congrArg abs (by ring)
      _ ≤ |-(E₁ h-A)|+|E₁ h-E₂ h|+|E₂ h-B| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C₁*h^N+C₃*h^N+C₂*h^N := by
        rw [abs_neg]
        exact add_le_add (add_le_add hb₁ hb₃) hb₂
      _ = _ := by ring
  exact sub_eq_zero.mp (CalderonPatch.finite_power_coefficient_eq_zero hB k (Nat.lt_succ_self k))

theorem scale_rapid_measured_difference
    (E₁ E₂ : ℝ → ℝ) (N : ℕ) (C : ℝ)
    (hB : ∀ h : ℝ,0<h → |E₁ h-E₂ h|≤C*h^N) :
    ∀ h : ℝ,0<h → h≤1 → |h*E₁ h-h*E₂ h|≤C*h^N := by
  intro h hh hh1
  rw [←mul_sub,abs_mul,abs_of_pos hh]
  exact (mul_le_mul hh1 (hB h hh) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end WeightedCalderon.BoundaryRapid
