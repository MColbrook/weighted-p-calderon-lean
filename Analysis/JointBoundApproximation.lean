module

public import SmoothVectorAlgebra
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Smooth approximation preserving the exact joint L-infinity bound

A common scalar normalization tends to one, preserves every smooth core
property, and enforces the joint bound at every approximation index.
The continuous observation is later the genuine Euclidean L-infinity map.
No bound-preserving mollification theorem is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open Filter
open scoped Topology

noncomputable section

theorem exists_joint_bounded_core_approximation
    {T X Y : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : T →ₗ[ℝ] X) (J : X →L[ℝ] Y)
    (δ : ℝ) (hδ : 0 < δ) (U V : X)
    (hsmall : ‖J U‖ + ‖J V‖ ≤ δ)
    (f g : ℕ → T)
    (hf : Tendsto (fun j => E (f j)) atTop (𝓝 U))
    (hg : Tendsto (fun j => E (g j)) atTop (𝓝 V)) :
    ∃ f' g' : ℕ → T,
      Tendsto (fun j => E (f' j)) atTop (𝓝 U) ∧
      Tendsto (fun j => E (g' j)) atTop (𝓝 V) ∧
      ∀ j, ‖J (E (f' j))‖ + ‖J (E (g' j))‖ ≤ δ := by
  let S (j : ℕ) := ‖J (E (f j))‖ + ‖J (E (g j))‖
  let a (j : ℕ) := δ / max δ (S j)
  have hS : Tendsto S atTop (𝓝 (‖J U‖ + ‖J V‖)) :=
    ((J.continuous.tendsto U).comp hf).norm.add
      (((J.continuous.tendsto V).comp hg).norm)
  have hmax : Tendsto (fun j => max δ (S j)) atTop (𝓝 δ) := by
    simpa only [max_eq_left hsmall] using (tendsto_const_nhds (x := δ)).max hS
  have ha : Tendsto a atTop (𝓝 (1 : ℝ)) := by
    simpa only [a, Pi.div_apply, div_self (ne_of_gt hδ)] using!
      (tendsto_const_nhds (x := δ)).div hmax (ne_of_gt hδ)
  have hap (j : ℕ) : 0 ≤ a j :=
    div_nonneg hδ.le (hδ.le.trans (le_max_left _ _))
  have hprod (j : ℕ) : a j * S j ≤ δ := by
    calc
      a j * S j ≤ a j * max δ (S j) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hap j)
      _ = δ := div_mul_cancel₀ δ (ne_of_gt (hδ.trans_le (le_max_left _ _)))
  refine ⟨fun j => a j • f j, fun j => a j • g j, ?_, ?_, ?_⟩
  · simpa only [map_smul, one_smul] using ha.smul hf
  · simpa only [map_smul, one_smul] using ha.smul hg
  · intro j
    simpa only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hap j),
      ← mul_add, S] using hprod j


end

end WeightedCalderon.Nonlinear
