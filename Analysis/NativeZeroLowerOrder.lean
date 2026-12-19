module

public import PDE.Elliptic.Variational.InteriorLowerOrder

/-! Literal zero drift/potential for the native L-infinity coefficient action.
The action is the genuine Lp multiplication action, so the proof uses actual AE
representatives, not an assumed scalar action simplification. AI-author Codex
Codex AI; reuses pinned PDEAtlas and Mathlib (Apache-2.0). -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem native_zero_coefficient_smul (V : Set E) (v : DerivLp n 2 V) :
    (0 : DerivLp n ∞ V) • v = 0 := by
  apply Lp.ext
  have hp := mulLpLeft_apply_ae (p := 2) (0 : DerivLp n ∞ V) v
  simp only [mulLpLeft_apply] at hp
  filter_upwards [hp,Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n V),
    Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)] with x hx h0 hz
  simpa only [h0,hz,Pi.zero_apply,zero_mul] using hx

 theorem native_lowerOrder_zero (V : Set E) :
    interiorLowerOrderOperator (0 : Fin n → DerivLp n ∞ V)
      (0 : DerivLp n ∞ V) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [interiorLowerOrderOperator_apply,Pi.zero_apply,
    native_zero_coefficient_smul,Finset.sum_const_zero,add_zero,
    ContinuousLinearMap.zero_apply]

 theorem native_full_zero_iff_principal (V : Set E)
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (F : DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V) :
    IsInteriorWeakFullDivergenceSolution A 0 0 F u ↔
      IsInteriorWeakDivergenceSolution A F u := by
  rw [isInteriorWeakFullDivergenceSolution_iff,native_lowerOrder_zero]
  simp only [ContinuousLinearMap.zero_apply,sub_zero]


end WeightedCalderon.DistributionRegularity
end
