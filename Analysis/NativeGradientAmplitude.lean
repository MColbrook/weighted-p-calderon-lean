module

public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The actual local gradient amplitude is a genuine L-infinity norm

A true native gradient cap constructs an actual vector-valued L-infinity
class with exactly that weak gradient a.e. Its genuine norm is at most
the given cap and bounds the original weak gradient a.e. The zero-norm
branch is proved to be the actual zero gradient a.e.; the other branch
has positive amplitude for normalization. No arbitrary essential-supremum
or gradient norm certificate is supplied.
Author: Codex AI; reuse Mathlib's actual Lp norm.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_actual_native_gradient_amplitude {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 V) (B : ℝ) (hB : 0 ≤ B)
    (hcap : ∀ᵐ x ∂domainMeasure n V, ‖wkpGradientCLM U x‖ ≤ B) :
    ∃ Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V),
      (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] wkpGradientCLM U ∧
      ‖Q‖ ≤ B ∧
      (∀ᵐ x ∂domainMeasure n V, ‖wkpGradientCLM U x‖ ≤ ‖Q‖) ∧
      (‖Q‖=0 → (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n V] (fun _ => 0)) ∧
      (0 < ‖Q‖ ∨ (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n V] (fun _ => 0)) := by
  have hm : MemLp (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      ∞ (domainMeasure n V) := memLp_top_of_bound (Lp.memLp (wkpGradientCLM U)).aestronglyMeasurable B hcap
  let Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V) := hm.toLp _
  have hrep : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
      wkpGradientCLM U := hm.coeFn_toLp
  have hnorm : ‖Q‖ = lpNorm (wkpGradientCLM U) ∞ (domainMeasure n V) := by
    rw [Lp.norm_def,eLpNorm_congr_ae hrep,toReal_eLpNorm]
  have hb : ∀ᵐ x ∂domainMeasure n V, ‖wkpGradientCLM U x‖ ≤ ‖Q‖ := by
    rw [hnorm]
    exact ae_le_lpNorm_exponent_top hm
  have hz : ‖Q‖=0 → (wkpGradientCLM U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n V] (fun _ => 0) := by
    intro hzero
    have hQzero : Q=0 := norm_eq_zero.mp hzero
    have hQfn : (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0) := by
      rw [hQzero]
      exact Lp.coeFn_zero _ _ _
    exact hrep.symm.trans hQfn
  refine ⟨Q,hrep,?_,hb,hz,?_⟩
  · apply Lp.norm_top_le_of_ae_bound hB
    filter_upwards [hrep,hcap] with x hx hcx
    rwa [hx]
  · by_cases hzero : ‖Q‖=0
    · exact Or.inr (hz hzero)
    · exact Or.inl (lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hzero))


end WeightedCalderon.CriticalRegularity
