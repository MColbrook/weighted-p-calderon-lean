module

public import CappedWeightedNativeEquation
public import CappedWeightedCoefficientGraph
public import CappedWeightedLoadBound
public import CappedCompactGradientBudget

/-!
# The actual weighted capped weak PDE gives a genuine bounded-load gradient system

An arbitrary native H1 unknown with the true weighted capped equation and
its genuine relative-energy bound acquires a true local H2 graph. The
actual interior weak-PDE Moser estimate derives its essential gradient cap.
The literal exp(b)-weighted capped Hessian is constructed as actual bounded
measurable elliptic coefficients, and its scalar Hessian-b loads are actual
bounded L2 classes. Every first derivative satisfies the genuine full H10
linear equation. No unknown regularity, gradient cap, coefficient, load or
linearized-equation certificate is a premise. The ellipticity constants
retain their fixed epsilon/L dependence.
Author of this assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_actual_capped_weighted_bounded_load_system {n : ℕ} (hn : 0 < n)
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
    ∃ (W : WkpSpaceOn n 2 2 V) (α Λ M N : ℝ)
      (C : Fin n → Fin n → DerivLp n ∞ V) (f : Fin n → DerivLp n 2 V),
      lowerOrderCLM (by omega : 1 ≤ 2) W = restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
      0 < α ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < N ∧
      (∀ᵐ x ∂domainMeasure n V, ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ N) ∧
      (∀ i j, (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => Real.exp (b x)*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
      (∀ i j, ‖C i j‖ ≤ Λ) ∧ AEUniformlyElliptic C α ∧
      (∀ k, (f k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => Real.exp (b x) * ⟪cappedRegularizedFlux p 1 ε L
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
          fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) ∧
      (∀ k, ∀ᵐ x ∂domainMeasure n V, ‖f k x‖ ≤ M) ∧
      ∀ k : Fin n, IsInteriorWeakDivergenceSolution C (f k) (partialDerivCLM k W) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨W,hW,hcompact⟩ := exists_actual_weighted_capped_compact_gradient_equation
    hΩ hΩb hV hVc hVΩ p ε L hp hε hLpos b hb hbc U hweak
  obtain ⟨N,hN,hbudget⟩ := exists_uniform_capped_gradient_budget_on_compact hn hΩ hΩb hΩne
    p hp b hb hbc E0 hE0 (closure V) hVc hVΩ
  have hcap0 := hbudget (fun _ : ℕ => ε) (fun _ : ℕ => L) (fun _ => hε) (fun _ => hε1)
    (fun _ => hL) (fun _ => U) (fun _ => hweak) (fun _ => henergy) 0
  have hsub : V ⊆ Ω := subset_closure.trans hVΩ
  have hcapU : ∀ᵐ x ∂domainMeasure n V, ‖wkpGradientCLM U x‖ ≤ N := by
    filter_upwards [hcap0.filter_mono (ae_mono (domainMeasure_le hsub)),ae_restrict_mem hV.measurableSet]
      with x hx hvx
    exact hx (subset_closure hvx)
  have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.measurableSet hsub U
  have hcapW : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ N := by
    filter_upwards [hgrad,hcapU] with x hx hux
    simpa only [hx] using hux
  obtain ⟨α,Λ,C,hα,hΛ,hC,hCnorm,hCell⟩ := exists_actual_capped_weighted_coefficients
    p ε L hp hε hLpos b hb hbc W
  obtain ⟨M,hM,hloads⟩ := exists_actual_capped_weighted_Hessian_load
    (hVc.isBounded.subset subset_closure) p hp b hb hbc N hN.le
  obtain ⟨f,hf,hfbnd⟩ := hloads ε hε hε1 L hL W hcapW
  have heq := weighted_capped_native_equation_of_actual_compact_equation hV
    p ε L hε hLpos b W C hC f hf (fun k ψ => (hcompact k ψ).2.2)
  exact ⟨W,α,Λ,M,N,C,f,hW,hα,hΛ,hM,hN,hcapW,hC,hCnorm,hCell,hf,hfbnd,heq⟩


end WeightedCalderon.CriticalRegularity
