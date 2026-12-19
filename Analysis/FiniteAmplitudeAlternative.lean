module

public import NativeComponentAmplitudeDrop

/-!
# Actual finite-scale selection for an amplitude-or-event recurrence

This elementary induction retains the true finite stopping index: either
an event occurs before N, or N genuine amplitude drops give tau^N times
the initial amplitude. A real positive target chooses N before every
sequence/event family. The actual PDE alternative supplies the recurrence
later; no desired PDE estimate or regularity certificate is hidden here.
Author: Codex AI; reuse Mathlib real geometric limits.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open Filter
open scoped Topology

set_option autoImplicit false

theorem finite_amplitude_drop_or_event
    (A : ℕ → ℝ) (P : ℕ → Prop) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : ∀ j : ℕ,A (j+1) ≤ τ*A j ∨ P j) (N : ℕ) :
    A N ≤ τ^N*A 0 ∨ ∃ j : ℕ,j<N ∧ P j := by
  induction N with
  | zero => exact Or.inl (by simp)
  | succ N ih =>
    rcases ih with hBound | hEvent
    · rcases hstep N with hDrop | hPN
      · apply Or.inl
        calc
          A (N+1) ≤ τ*A N := hDrop
          _ ≤ τ*(τ^N*A 0) := mul_le_mul_of_nonneg_left hBound hτ
          _ = τ^(N+1)*A 0 := by rw [pow_succ]; ring
      · exact Or.inr ⟨N,Nat.lt_succ_self N,hPN⟩
    · obtain ⟨j,hj,hP⟩ := hEvent
      exact Or.inr ⟨j,hj.trans (Nat.lt_succ_self N),hP⟩

theorem exists_uniform_finite_amplitude_threshold_or_event
    {τ B ε : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hε : 0 < ε) :
    ∃ N : ℕ,∀ (A : ℕ → ℝ) (P : ℕ → Prop),A 0 ≤ B →
      (∀ j : ℕ,A (j+1) ≤ τ*A j ∨ P j) →
      A N ≤ ε ∨ ∃ j : ℕ,j<N ∧ P j := by
  have hlim : Tendsto (fun j : ℕ => τ^j*B) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ hτ1).mul_const B
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨N,?_⟩
  intro A P hA hstep
  rcases finite_amplitude_drop_or_event A P hτ hstep N with hBound | hEvent
  · exact Or.inl ((hBound.trans (mul_le_mul_of_nonneg_left hA (pow_nonneg hτ N))).trans (hN N le_rfl).le)
  · exact Or.inr hEvent


end WeightedCalderon.CriticalRegularity
