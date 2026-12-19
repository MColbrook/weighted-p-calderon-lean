module

public import CappedWeightedH2
public import CompactScalarSobolevMultiplier
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Flux
public import PDE.FDeriv.PartialDeriv.Support

/-!
# The actual capped flux and logarithmic forcing acquire H1 from H2

This constructs the Sobolev graphs from the true weak derivatives of the
H2 unknown and the actual globally Lipschitz capped flux. Multiplication by
the compact smooth derivatives of b constructs the literal logarithmic
forcing. Neither a smooth unknown nor a forcing-regularity certificate is
assumed. This is a fixed-epsilon/fixed-cap statement; its constants are not
asserted uniform as either regularization is removed.

Reuse: PDEAtlas Team, Apache-2.0, commit
5667695a5658fd715b2b0066e961f33fe056b258: the proved Banach weak chain rule,
H2 gradient commutation, and actual compact smooth Sobolev multipliers.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_capped_H1_flux_and_log_forcing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω) :
    ∃ (Q : Fin n → WkpSpaceOn n 1 2 Ω) (F : WkpSpaceOn n 1 2 Ω),
      (∀ᵐ x ∂domainMeasure n Ω, ∀ i,
        wkpBaseCoordinateCLM (Q i) x = cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      (∀ᵐ x ∂domainMeasure n Ω, ∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
          fderiv ℝ (cappedRegularizedFlux p 1 ε L)
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x) i) ∧
      (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ := by
  classical
  have hA : ContDiff ℝ 1 (cappedRegularizedFlux p 1 ε L :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)
  obtain ⟨Q, hQ, hDQ⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_H1_linearizedFlux
    hΩ hΩb hA (cappedRegularizedFlux_lipschitz p 1 ε L hp (by norm_num) hε hL) W
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hdb (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i b) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hb [i]
  let T (i : Fin n) : WkpSpaceOn n 1 2 Ω :=
    WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal)
      (PDE.partialDeriv i b) (hdb i) (hbc.partialDeriv i) (Q i)
  let F : WkpSpaceOn n 1 2 Ω := ∑ i, T i
  refine ⟨Q, F, hQ, hDQ, ?_⟩
  have hT := ae_all_iff.mpr fun i : Fin n =>
    WeakProblem.compactScalarSobolevMultiplier_base_ae O (2 : ENNReal)
      (PDE.partialDeriv i b) (hdb i) (hbc.partialDeriv i) (Q i)
  have hsum : wkpBaseCoordinateCLM F = ∑ i, wkpBaseCoordinateCLM (T i) := by
    simp only [F, map_sum]
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => wkpBaseCoordinateCLM (T i)),
    hT, hQ] with x hx hTx hQx
  rw [hx]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  rw [show wkpBaseCoordinateCLM (T i) x =
    PDE.partialDeriv i b x * wkpBaseCoordinateCLM (Q i) x from hTx i,
    hQx i, PDE.gradient_apply_eq_partialDeriv]


end WeightedCalderon.CriticalRegularity
