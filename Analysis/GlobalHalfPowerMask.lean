module

public import CountableInteriorCutoffs
public import PositiveGraphSeriesRepresentative
public import ZeroExtendedGraphProduct
public import CappedHalfPowerUniformBudget
public import CappedHalfPowerBounds

/-!
# Actual positive global mask with uniformly compact half-power product graphs

A true countable interior cutoff cover is constructed. Each actual weak
PDE half-power product graph has a uniform budget; its zero extension
preserves that graph and its norm. Explicit positive weights normalize all
those budgets, and the genuine infinite graph series gives one H10 graph
on the original bounded domain for every component. Its continuous mask
is positive at every interior point and chosen before all regularizations.
No global H2 graph, smooth unknown or supplied compactness bridge is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem exists_global_halfpower_compactness_mask {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous ζ ∧ (∀ x ∈ Ω, 0 < ζ x) ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L → ∀ U : WkpSpaceOn n 1 2 Ω,
        (∀ v : Wkp0SpaceOn n 1 2 Ω,
          Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) →
        (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
        ∃ T : Fin n → Wkp0SpaceOn n 1 2 Ω,
          (∀ k, ‖T k‖ ≤ 2) ∧
          (∀ᵐ x ∂domainMeasure n Ω, ∀ k : Fin n, baseCoordCLM (T k) x =
            ζ x * (cappedHalfPower p ε L (wkpGradientCLM U x)) k) := by
  obtain ⟨z, R, η, hR, hηsupport, hηone, hηbounds, hcover⟩ :=
    exists_countable_interior_cutoff_cover n hΩ hΩne
  let V := fun i => ball (z i) (2 * R i)
  have hVopen i : IsOpen (V i) := isOpen_ball
  have hVcompact i : IsCompact (closure (V i)) := isBounded_ball.isCompact_closure
  have hVclosure i : closure (V i) ⊆ Ω := by
    dsimp [V]
    rw [closure_ball (z i) (by linarith [(hR i).1] : 2 * R i ≠ 0)]
    exact (hR i).2
  have hVΩ i : V i ⊆ Ω := subset_closure.trans (hVclosure i)
  have hηV i : tsupport (η i).toFun ⊆ V i :=
    (hηsupport i).trans (ball_subset_ball (by linarith [(hR i).1]))
  have hbudget i := exists_uniform_native_halfpower_H10_budget hΩ hΩb
    (hVopen i) (hVcompact i) (hVclosure i) p hp b hb hbc (η i) (hηV i)
  choose C hC hfamily using hbudget
  let B := fun i => Real.sqrt (C i * E0)
  let ζ := compactnessSeriesMask B (fun i => (η i).toFun)
  have hζcont : Continuous ζ := compactnessSeriesMask_continuous B (fun i => (η i).toFun)
    (fun i => (η i).contDiff.continuous) hηbounds
  have hζpos : ∀ x ∈ Ω, 0 < ζ x := by
    intro x hx
    apply compactnessSeriesMask_pos B (fun i => (η i).toFun) hηbounds x
    rw [hcover] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, by change 0 < (η i) x; rw [hηone i x hi]; norm_num⟩
  refine ⟨ζ, hζcont, hζpos, (fun x => ⟨compactnessSeriesMask_nonneg B _ hηbounds x,
    compactnessSeriesMask_le_two B _ hηbounds x⟩), ?_⟩
  intro ε hε L hL U hweak henergy
  have hT i := hfamily i E0 hE0 ε hε L hL U hweak henergy
  choose T hTbase hTnorm using hT
  let A (i : ℕ) (k : Fin n) : Wkp0SpaceOn n 1 2 Ω :=
    ZeroTrace.zeroExtendH10ToSuperset (hVopen i) hΩ (hVΩ i) (T i k)
  have hAnorm i k : ‖A i k‖ ≤ B i := by
    rw [show ‖A i k‖ = ‖T i k‖ from ZeroTrace.norm_zeroExtendH10ToSuperset (hVopen i) hΩ (hVΩ i) (T i k)]
    exact Real.le_sqrt_of_sq_le
      ((Finset.single_le_sum (fun j _ => sq_nonneg ‖T i j‖) (Finset.mem_univ k)).trans (hTnorm i))
  have hAbase i k : (baseCoordCLM (A i k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => (η i) x * (cappedHalfPower p ε L (wkpGradientCLM U x)) k := by
    apply zeroExtended_H10_product_rep hΩ (hVopen i) (hVΩ i)
      (η i).toFun (fun x => (cappedHalfPower p ε L (wkpGradientCLM U x)) k) (hηV i) (T i k)
    filter_upwards [hTbase i] with x hx
    exact hx k
  have hW k := exists_H10_positive_series_product B (fun i => (η i).toFun) hηbounds
    (fun x => (cappedHalfPower p ε L (wkpGradientCLM U x)) k)
    (fun i => A i k) (fun i => hAnorm i k) (fun i => hAbase i k)
  choose W hWnorm hWbase using hW
  exact ⟨W, hWnorm, ae_all_iff.mpr hWbase⟩


end WeightedCalderon.CriticalRegularity
