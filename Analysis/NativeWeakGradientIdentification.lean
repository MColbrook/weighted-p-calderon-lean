module

public import HigherLpUniformIntegrability
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.ExponentRestriction
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Identification of an actual global weak scalar graph gradient with its a.e. limit

A true uniform native W1q bound, q>1, constructs higher-Lq gradient control.
The proved Holder/Vitali theorem gives genuine global strong L1 convergence.
Continuous exponent lowering identifies that L1 sequence with a native
graph-gradient CLM. Actual weak scalar evaluations along the same ultrafilter
and real dual separation force the limiting gradient to be that of the
actual scalar graph. No distributional/PDE identification bridge is assumed.
Author: Codex AI; reuse Mathlib dual separation.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem native_weak_gradient_eq_ae_limit {n : ℕ} {q : ENNReal} [Fact (1 ≤ q)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n Ω)]
    (hq : 1 < q) (hqtop : q ≠ ∞)
    (V : ℕ → WkpSpaceOn n 1 q Ω) (W : WkpSpaceOn n 1 q Ω)
    (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (hweak : ∀ ell : StrongDual ℝ (WkpSpaceOn n 1 q Ω),
      Tendsto (fun j => ell (V j)) (F : Filter ℕ) (𝓝 (ell W)))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ j, ‖V j‖ ≤ B)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (halim : ∀ᵐ x ∂domainMeasure n Ω,
      Tendsto (fun j => wkpGradientCLM (V j) x) atTop (𝓝 (a x))) :
    (wkpGradientCLM W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω] a := by
  let C := ‖wkpGradientCLM (n := n) (p := q) (Ω := Ω)‖ * B
  have hOp := ContinuousLinearMap.opNorm_nonneg (wkpGradientCLM (n := n) (p := q) (Ω := Ω))
  have hC : 0 ≤ C := mul_nonneg hOp hB
  have hgradBound j : eLpNorm (fun x => wkpGradientCLM (V j) x) q (domainMeasure n Ω) ≤ Real.toNNReal C := by
    change eLpNorm (fun x => wkpGradientCLM (V j) x) q (domainMeasure n Ω) ≤ ENNReal.ofReal C
    apply (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top (wkpGradientCLM (V j))) hC).2
    have hh := (wkpGradientCLM (n := n) (p := q) (Ω := Ω)).le_opNorm (V j)
    exact hh.trans (mul_le_mul_of_nonneg_left (hbound j) hOp)
  obtain ⟨ha1, hL1⟩ := memLp_one_and_tendsto_L1_of_uniform_higher_Lp_bound_ae (domainMeasure n Ω)
    hq hqtop (fun j x => wkpGradientCLM (V j) x) a
    (fun j => (Lp.memLp (wkpGradientCLM (V j))).aestronglyMeasurable) (Real.toNNReal C) hgradBound halim
  let A : Lp (EuclideanSpace ℝ (Fin n)) 1 (domainMeasure n Ω) := ha1.toLp a
  let J : WkpSpaceOn n 1 q Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 1 (domainMeasure n Ω) :=
    (wkpGradientCLM (p := (1 : ENNReal))).comp (lowerExponentOfFiniteMeasureCLM hq.le)
  have hJae (Y : WkpSpaceOn n 1 q Ω) :
      (J Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω]
        fun x => wkpGradientCLM Y x := lowerExponent_gradient_ae hq.le Y
  have hJlim : Tendsto (fun j => J (V j)) atTop (𝓝 A) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun j => J (V j)) a ha1).2
    convert! hL1 using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [hJae (V j)] with x hx
    exact congrArg (fun y => y - a x) hx
  have heq : J W = A := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro ell
    have hw := hweak (ell.comp J)
    have hs := ell.continuous.continuousAt.tendsto.comp (hJlim.mono_left hF)
    exact tendsto_nhds_unique hw hs
  have hWa := hJae W
  rw [heq] at hWa
  exact hWa.symm.trans ha1.coeFn_toLp


end WeightedCalderon.CriticalRegularity
