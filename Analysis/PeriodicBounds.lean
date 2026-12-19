module

public import ParametricSmooth
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Uniform compact-parameter bounds for actual periodic families

The fast variable ranges over all of ℝ. It is reduced to an actual full
period before compactness is used. The uniform nonvanishing theorem uses
joint continuity and the tube lemma, with no Taylor remainder assumed.
-/

@[expose] public section

namespace WeightedCalderon.PeriodicBounds

open Set
open scoped Topology

variable {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]

theorem exists_norm_bound (K : Set E) (hK : IsCompact K) (T : ℝ) (hT : 0 < T)
    (f : E × ℝ → F) (hf : ContinuousOn f (K ×ˢ (univ : Set ℝ)))
    (hperiodic : ∀ x ∈ K, Function.Periodic (fun s => f (x, s)) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ s : ℝ, ‖f (x, s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) T))).exists_bound_of_continuousOn
    (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max 0 C, le_max_left _ _, fun x hx s => ?_⟩
  obtain ⟨t, ht, heq⟩ := (hperiodic x hx).exists_mem_Ico₀ hT s
  rw [heq]
  exact (hC (x, t) ⟨hx, ht.1, ht.2.le⟩).trans (le_max_right _ _)

theorem exists_norm_bound_global (K : Set E) (hK : IsCompact K) (T : ℝ) (hT : 0 < T)
    (f : E × ℝ → F) (hf : Continuous f)
    (hperiodic : ∀ x ∈ K, Function.Periodic (fun s => f (x, s)) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ s : ℝ, ‖f (x, s)‖ ≤ C :=
  exists_norm_bound K hK T hT f hf.continuousOn hperiodic

/-- A jointly continuous family with a positive lower bound at h=0
stays uniformly nonzero for small |h|, on every compact slow set and the
entire unbounded fast axis. Periodicity is required for every parameter h. -/
theorem exists_uniform_nonvanishing (K : Set E) (hK : IsCompact K)
    (T : ℝ) (hT : 0 < T) (G : (E × ℝ) × ℝ → F) (hG : Continuous G)
    (hperiodic : ∀ h : ℝ, ∀ x ∈ K,
      Function.Periodic (fun s => G ((x, s), h)) T)
    (c : ℝ) (hc : 0 < c) (hleading : ∀ x ∈ K, ∀ s : ℝ, 2 * c ≤ ‖G ((x, s), 0)‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ s h : ℝ, |h| < ε → c < ‖G ((x, s), h)‖ := by
  let S : Set ((E × ℝ) × ℝ) := {z | c < ‖G z‖}
  have hS : IsOpen S := isOpen_lt continuous_const hG.norm
  have hsub : (K ×ˢ Icc (0 : ℝ) T) ×ˢ ({0} : Set ℝ) ⊆ S := by
    rintro ⟨⟨x, s⟩, h⟩ ⟨⟨hx, _⟩, hh⟩
    have hh0 : h = 0 := mem_singleton_iff.mp hh
    subst h
    change c < ‖G ((x, s), 0)‖
    exact lt_of_lt_of_le (by linarith : c < 2 * c) (hleading x hx s)
  obtain ⟨V, W, _, hW, hKV, h0W, hVW⟩ :=
    generalized_tube_lemma (hK.prod isCompact_Icc) isCompact_singleton hS hsub
  have hz : (0 : ℝ) ∈ W := h0W (mem_singleton _)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hz)
  refine ⟨ε, hε, fun x hx s h hh => ?_⟩
  obtain ⟨t, ht, heq⟩ := (hperiodic h x hx).exists_mem_Ico₀ hT s
  rw [heq]
  apply hVW
  refine ⟨hKV ⟨hx, ht.1, ht.2.le⟩, hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh

end WeightedCalderon.PeriodicBounds
