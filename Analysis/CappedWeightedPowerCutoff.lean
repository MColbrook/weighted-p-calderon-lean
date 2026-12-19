module

public import CappedWeightedPowerSobolev
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-!
# Actual zero-boundary weighted half-power graphs and cutoff energy

Multiplication by a genuine compact cutoff constructs native H10 fields.
Their actual vector weak gradients, squared base size and derivative
energy bound are proved. The relative factor depending on p and r remains
explicit and independent of original epsilon/L and the auxiliary test cap.
Reuse: PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258, zero-boundary localization.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actual_cutoff_H1_gradient_ae {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hη : tsupport η.toFun ⊆ V) (Q : WkpSpaceOn n 1 2 V) :
    ∀ᵐ x ∂domainMeasure n V,
      wkpGradientCLM (cutoffH1ToH10 hV η hη Q : WkpSpaceOn n 1 2 V) x =
        η x • wkpGradientCLM Q x + wkpBaseCoordinateCLM Q x • gradient η.toFun x := by
  have hcut := ae_all_iff.mpr fun k : Fin n => cutoffCLM_singleDeriv_apply_ae η Q k
  filter_upwards [hcut, wkpGradientCLM_apply_ae Q,
    wkpGradientCLM_apply_ae (cutoffH1ToH10 hV η hη Q : WkpSpaceOn n 1 2 V)] with x hc hq hu
  apply PiLp.ext
  intro k
  calc
    _ = ((cutoffCLM η Q).val (singleDerivIndex n k)) x := hu k
    _ = η x * wkpCoordinateCLM (singleDerivIndex n k) Q x +
        PDE.partialDeriv k η.toFun x * wkpBaseCoordinateCLM Q x := by
      simpa only [PDE.iteratedPartialDeriv, wkpCoordinateCLM_apply, wkpBaseCoordinateCLM_apply] using! hc k
    _ = _ := by
      change η x * wkpCoordinateCLM (singleDerivIndex n k) Q x +
        PDE.partialDeriv k η.toFun x * wkpBaseCoordinateCLM Q x =
        η x * (wkpGradientCLM Q x) k + wkpBaseCoordinateCLM Q x * (gradient η.toFun x) k
      rw [hq k, PDE.gradient_apply_eq_partialDeriv]
      simp only [wkpCoordinateCLM_apply]
      ring

theorem norm_add_sq_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem exists_actual_weighted_power_H10_cutoffs {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (p ε L r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 V)
    (η : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hη : tsupport η.toFun ⊆ V) :
    ∃ U : Fin n → Wkp0SpaceOn n 1 2 V,
      (∀ᵐ x ∂domainMeasure n V, ∀ i : Fin n,
        baseCoordCLM (U i) x = η x * cappedWeightedPowerMap p ε L r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      (∀ᵐ x ∂domainMeasure n V,
        (∑ i : Fin n, (baseCoordCLM (U i) x) ^ 2) =
          (η x) ^ 2 * cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
            ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2) ∧
      (∀ᵐ x ∂domainMeasure n V,
        (∑ i : Fin n, ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V) x‖ ^ 2) ≤
          2 * (cappedPowerFactor p r) ^ 2 * (η x) ^ 2 *
            cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x * weakSecondEnergy W x +
          2 * cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
            ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2 * ‖gradient η.toFun x‖ ^ 2) := by
  classical
  obtain ⟨Q, hbaseQ, _, hsizeQ, henergyQ⟩ := exists_actual_weighted_power_H1_graphs
    hV hVb p ε L r τ hp hε hL hr hτ W
  let U (i : Fin n) : Wkp0SpaceOn n 1 2 V := cutoffH1ToH10 hV η hη (Q i)
  have hbaseU := ae_all_iff.mpr fun i : Fin n => cutoffCLM_base_apply_ae η (Q i)
  have hgradU := ae_all_iff.mpr fun i : Fin n => actual_cutoff_H1_gradient_ae hV η hη (Q i)
  refine ⟨U, ?_, ?_, ?_⟩
  · filter_upwards [hbaseU, hbaseQ] with x hu hq
    intro i
    change ((cutoffCLM η (Q i)).val (baseIndex n 1)) x = _
    exact (hu i).trans (congrArg (η x * ·) (hq i))
  · filter_upwards [hbaseU, hsizeQ] with x hu hs
    calc
      (∑ i : Fin n, (baseCoordCLM (U i) x) ^ 2) =
          (η x) ^ 2 * (∑ i : Fin n, (wkpBaseCoordinateCLM (Q i) x) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change (((cutoffCLM η (Q i)).val (baseIndex n 1)) x) ^ 2 = _
        rw [hu i]
        exact mul_pow _ _ 2
      _ = _ := by rw [hs]; ring
  · filter_upwards [hgradU, hsizeQ, henergyQ] with x hu hs he
    have hper (i : Fin n) : ‖wkpGradientCLM (U i : WkpSpaceOn n 1 2 V) x‖ ^ 2 ≤
        2 * (η x) ^ 2 * ‖wkpGradientCLM (Q i) x‖ ^ 2 +
          2 * (wkpBaseCoordinateCLM (Q i) x) ^ 2 * ‖gradient η.toFun x‖ ^ 2 := by
      rw [hu i]
      simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using
        norm_add_sq_two (η x • wkpGradientCLM (Q i) x)
          (wkpBaseCoordinateCLM (Q i) x • gradient η.toFun x)
    calc
      _ ≤ ∑ i : Fin n, (2 * (η x) ^ 2 * ‖wkpGradientCLM (Q i) x‖ ^ 2 +
          2 * (wkpBaseCoordinateCLM (Q i) x) ^ 2 * ‖gradient η.toFun x‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hper i
      _ = 2 * (η x) ^ 2 * (∑ i : Fin n, ‖wkpGradientCLM (Q i) x‖ ^ 2) +
          2 * (∑ i : Fin n, (wkpBaseCoordinateCLM (Q i) x) ^ 2) * ‖gradient η.toFun x‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ 2 * (η x) ^ 2 * ((cappedPowerFactor p r) ^ 2 * cappedConstitutiveWeight p ε L W x *
          cappedGradientTestWeight r τ W x * weakSecondEnergy W x) +
          2 * (cappedConstitutiveWeight p ε L W x * cappedGradientTestWeight r τ W x *
            ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ^ 2) * ‖gradient η.toFun x‖ ^ 2 := by
        rw [hs]
        exact add_le_add (mul_le_mul_of_nonneg_left he
          (show 0 ≤ 2 * (η x) ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
      _ = _ := by ring


end WeightedCalderon.CriticalRegularity
