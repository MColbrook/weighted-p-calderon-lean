module

public import SourceExtension
public import WeightedMeasure

/-!
# Construct a bounded positive global smooth weight from the original local one

The manuscript gives gamma smooth only near the closed bounded domain. A
proved compact logarithm extension gives the actual global exp(b) agreeing
near that closure. Compactness then constructs fixed global positive upper
and lower weight bounds and a global bound for the actual gradient of b.
None of these bounds concerns the unknown PDE gradient.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter
open WeakProblem
open scoped InnerProductSpace ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem smooth_compact_scalar_and_gradient_bounds {n : ℕ}
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ x, |b x| ≤ B ∧ ‖gradient b x‖ ≤ D := by
  have hK : IsCompact (tsupport b) := hbc
  have hg : Continuous (gradient b) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ b x))
    exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (hb.continuous_fderiv (by simp))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hb.continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 B, max 0 D, le_max_left _ _, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport b
  · have hbx : |b x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
    exact ⟨hbx.trans (le_max_right _ _), (hD x hx).trans (le_max_right _ _)⟩
  · have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hg0 : gradient b x = 0 := by
      change (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ b x) = 0
      rw [fderiv_of_notMem_tsupport ℝ hx, map_zero]
    exact ⟨by simpa only [hb0, abs_zero] using le_max_left (0 : ℝ) B,
      by simpa only [hg0, norm_zero] using le_max_left (0 : ℝ) D⟩

theorem exists_original_weight_global_log_bounds {n : ℕ} (D : SmoothBoundedDomain n)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ) :
    ∃ (b : Space n → ℝ) (V : TopologicalSpace.Opens (Space n)) (c C B : ℝ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      closure (D.carrier : Set (Space n)) ⊆ (V : Set (Space n)) ∧
      (∀ x ∈ (V : Set (Space n)), Real.exp (b x) = γ x) ∧
      0 < c ∧ 0 < C ∧ 0 ≤ B ∧
      (∀ x, c ≤ Real.exp (b x) ∧ Real.exp (b x) ≤ C ∧ ‖gradient b x‖ ≤ B) := by
  obtain ⟨O, hΩO, hγO⟩ := hγ.1
  let A : Set (Space n) := (O : Set (Space n)) ∩ γ ⁻¹' Ioi 0
  have hA : IsOpen A := hγO.continuousOn.isOpen_inter_preimage O.isOpen isOpen_Ioi
  have hKA : closure (D.carrier : Set (Space n)) ⊆ A := fun x hx => ⟨hΩO hx, hγ.2 x hx⟩
  obtain ⟨b, V, hb, hbc, _, hV, hKV, _, hmatch, _, _⟩ :=
    Extension.exists_compact_log_extension (closure (D.carrier : Set (Space n))) A
      D.bounded.isCompact_closure hA hKA γ (hγO.mono inter_subset_left) (fun _ hx => hx.2)
  obtain ⟨M, B, hM, hB, hbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  refine ⟨b, ⟨V, hV⟩, Real.exp (-M), Real.exp M, B, hb, hbc, hKV, hmatch,
    Real.exp_pos _, Real.exp_pos _, hB, ?_⟩
  intro x
  obtain ⟨hbx, hgx⟩ := hbound x
  obtain ⟨hlo, hup⟩ := abs_le.mp hbx
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hup, hgx⟩


end WeightedCalderon.CriticalRegularity
