module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Actual weak subsequences in separable real Hilbert spaces

This derives weak subsequence extraction from Mathlib's kernel-checked
sequential Banach–Alaoglu theorem and the actual Riesz isometry. The
conclusion is convergence of every actual scalar inner product, with the
original norm bound retained. No weak compactness conclusion is a field.
-/

@[expose] public section

namespace WeightedCalderon.HilbertWeak

open Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Every actual norm-bounded Hilbert sequence has an actual weakly
convergent subsequence. -/
theorem exists_inner_subsequence (u : ℕ → H) (B : ℝ) (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ (x : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖x‖ ≤ B ∧
      ∀ v : H, Tendsto (fun n => ⟪u (φ n), v⟫_ℝ) atTop (𝓝 ⟪x, v⟫_ℝ) := by
  let D : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  have hD (n : ℕ) : D n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) B := by
    change dist (InnerProductSpace.toDual ℝ H (u n)) 0 ≤ B
    simpa only [dist_zero_right, (InnerProductSpace.toDual ℝ H).norm_map] using hB n
  obtain ⟨d, hd, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := H) (0 : StrongDual ℝ H) B) hD
  let x : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual d)
  have hdnorm : ‖WeakDual.toStrongDual d‖ ≤ B := by
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hd
  have hxnorm : ‖x‖ ≤ B := by
    dsimp [x]
    rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
    exact hdnorm
  refine ⟨x, φ, hφ, hxnorm, ?_⟩
  intro v
  have heval : Tendsto (fun n => D (φ n) v) atTop (𝓝 (d v)) := by
    simpa only [Function.comp_def] using (WeakDual.eval_continuous v).continuousAt.tendsto.comp hlim
  have hx := (InnerProductSpace.toDual ℝ H).apply_symm_apply (WeakDual.toStrongDual d)
  have hxv := congrArg (fun f : StrongDual ℝ H => f v) hx
  change ⟪x, v⟫_ℝ = d v at hxv
  have hfun : (fun n => D (φ n) v) = (fun n => ⟪u (φ n), v⟫_ℝ) := by
    funext n
    rfl
  rw [hfun, ← hxv] at heval
  exact heval

omit [TopologicalSpace.SeparableSpace H] in
/-- The auxiliary separability assumption can be removed: the actual
countable sequence generates a separable closed Hilbert subspace. -/
theorem exists_inner_subsequence_general (u : ℕ → H) (B : ℝ) (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ (x : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖x‖ ≤ B ∧
      ∀ v : H, Tendsto (fun n => ⟪u (φ n), v⟫_ℝ) atTop (𝓝 ⟪x, v⟫_ℝ) := by
  let S : ClosedSubmodule ℝ H :=
    { toSubmodule := (Submodule.span ℝ (Set.range u)).topologicalClosure
      isClosed' := Submodule.isClosed_topologicalClosure _ }
  have hsep : TopologicalSpace.IsSeparable (S : Set H) :=
    ((Set.countable_range u).isSeparable.span (R := ℝ)).closure
  let _ : TopologicalSpace.SeparableSpace S := hsep.separableSpace
  let _ := S.isClosed'
  let _ : CompleteSpace S := inferInstance
  have huS (n : ℕ) : u n ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))
  let us : ℕ → S := fun n => ⟨u n, huS n⟩
  obtain ⟨x, φ, hφ, hx, hlim⟩ := exists_inner_subsequence us B (fun n => hB n)
  refine ⟨(x : H), φ, hφ, hx, ?_⟩
  intro v
  have heval (z : S) : ⟪(z : H), v⟫_ℝ = ⟪z, S.toSubmodule.orthogonalProjectionOnto v⟫_ℝ := by
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := S.toSubmodule) z v).symm
  have h := hlim (S.toSubmodule.orthogonalProjectionOnto v)
  have hfun : (fun n => ⟪u (φ n), v⟫_ℝ) =
      (fun n => ⟪us (φ n), S.toSubmodule.orthogonalProjectionOnto v⟫_ℝ) :=
    funext (fun n => heval (us (φ n)))
  rw [← hfun, ← heval x] at h
  exact h

omit [TopologicalSpace.SeparableSpace H] in
/-- An actual weak limit stays in an actual affine closed Hilbert subspace.
This derives weak closedness from orthogonality rather than assuming it. -/
theorem inner_limit_mem_affine (M : ClosedSubmodule ℝ H) (x₀ x : H) (u : ℕ → H)
    (hmem : ∀ n, u n - x₀ ∈ M)
    (hlim : ∀ v : H, Tendsto (fun n => ⟪u n, v⟫_ℝ) atTop (𝓝 ⟪x, v⟫_ℝ)) :
    x - x₀ ∈ M := by
  let z := x - x₀
  let w := z - M.toSubmodule.starProjection z
  have hw : w ∈ M.toSubmoduleᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hzero (n : ℕ) : ⟪u n - x₀, w⟫_ℝ = 0 := hw _ (hmem n)
  have hsub : Tendsto (fun n => ⟪u n - x₀, w⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ) := by
    simpa only [z, inner_sub_left] using (hlim w).sub_const ⟪x₀, w⟫_ℝ
  have hconst : Tendsto (fun n => ⟪u n - x₀, w⟫_ℝ) atTop (𝓝 0) := by
    have heq : (fun n => ⟪u n - x₀, w⟫_ℝ) = (fun _ => 0) := funext hzero
    rw [heq]
    exact tendsto_const_nhds
  have hz : ⟪z, w⟫_ℝ = 0 := tendsto_nhds_unique hsub hconst
  have hp : M.toSubmodule.starProjection z ∈ M := Submodule.starProjection_apply_mem _ _
  have hpw : ⟪M.toSubmodule.starProjection z, w⟫_ℝ = 0 := hw _ hp
  have hww : ⟪w, w⟫_ℝ = 0 := by
    change ⟪z - M.toSubmodule.starProjection z, w⟫_ℝ = 0
    rw [inner_sub_left, hz, hpw, sub_self]
  have hw0 : w = 0 := inner_self_eq_zero.mp hww
  have hzeq : z = M.toSubmodule.starProjection z := sub_eq_zero.mp hw0
  change z ∈ M
  rw [hzeq]
  exact hp

end WeightedCalderon.HilbertWeak
