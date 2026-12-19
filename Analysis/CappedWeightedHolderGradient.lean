module

public import CappedWeightedNativeSystem
public import ForcingHolderRepresentative
public import GradientMoserExponent

/-!
# Actual Holder weak gradients of the weighted capped H1 problem

The true weighted capped equation and its genuine relative-energy bound
construct H2, the actual bounded scalar-load differentiated system and
its actual essential component caps. The inhomogeneous De Giorgi/Campanato
proof then gives actual continuous Holder representatives of every weak
gradient coordinate on every smaller interior ball. No unknown smoothness,
gradient regularity, load, or linearized solver is a premise.
The exponent retains its real fixed-epsilon/fixed-L ellipticity dependence;
no original critical-gradient Holder estimate is asserted.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_actual_weighted_capped_holder_gradient {n : ℕ} (hn : 0 < n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 1 ≤ L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    (henergy : (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0) :
    ∃ β : NNReal, 0 < β ∧ β < 1 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → ball z R ⊆ V →
      ∀ k : Fin n, ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : NNReal),
        Continuous g ∧ HolderOnWith K β g (ball z (R/64)) ∧
        g =ᵐ[volume.restrict (ball z (R/64))] wkpCoordinateCLM (singleDerivIndex n k) U := by
  letI : Fact (0 < n) := ⟨hn⟩
  obtain ⟨W,α,Λ,M,N,C,f,hW,hα,hΛ,hM,hN,hcap,hC,hCnorm,hCell,hf,hfbnd,hlinear⟩ :=
    exists_actual_capped_weighted_bounded_load_system hn hΩ hΩb hΩne hV hVc hVΩ
      p ε L hp hε hε1 hL b hb hbc U hweak E0 hE0 henergy
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent n hn
  obtain ⟨β,hβ,hβ1,hholder⟩ := exists_holder_representative_of_bounded_weak_equation hq2 hq hα hΛ
  have hbase (k : Fin n) : wkpBaseCoordinateCLM (partialDerivCLM k W) =
      wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
    simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
      derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,DerivIndex.castOrder_singleDerivIndex]
    rfl
  have hcomponent k : ∀ᵐ x ∂domainMeasure n V, |wkpBaseCoordinateCLM (partialDerivCLM k W) x| ≤ N := by
    rw [hbase k]
    filter_upwards [hcap,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with x hx hrow
    have hi := PiLp.norm_apply_le (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k
    rw [hrow k,Real.norm_eq_abs] at hi
    exact hi.trans hx
  refine ⟨β,hβ,hβ1,?_⟩
  intro z R hR hball k
  obtain ⟨g,K,hg,hgh,hga⟩ := hholder V hV (hVc.isBounded.subset subset_closure)
    C hCnorm hCell (f k) (partialDerivCLM k W) (hlinear k) M hM (hfbnd k) N hN (hcomponent k) z R hR hball
  rw [hbase k,hW] at hga
  refine ⟨g,K,hg,hgh,hga.trans ?_⟩
  exact (restrictCLM_apply_ae hV.measurableSet (subset_closure.trans hVΩ) U (singleDerivIndex n k)).filter_mono
    (ae_mono (domainMeasure_le ((ball_subset_ball (by linarith : R/64 ≤ R)).trans hball)))


end WeightedCalderon.CriticalRegularity
