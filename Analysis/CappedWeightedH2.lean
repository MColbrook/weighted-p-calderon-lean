module

public import CappedWeightRemoval
public import PDE.Elliptic.Regularity.Quasilinear.Interior.GradientDensity

/-!
# Actual interior H2 seed for the constructed weighted capped H1 problem

The unknown starts in genuine H1. Removing exp(b) constructs the actual L2
forcing, and the proved uniform-quasilinear weak H1 theorem constructs the
actual restricted H2 graph. The estimate constant is chosen before b and
the unknown; dependence on epsilon and L remains explicit. No smoothness
certificate, H2 premise, or uniform limiting estimate is supplied.
Reuse: PDEAtlas Team's actual weak monotone-flux difference-quotient H2
proof, commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_weighted_capped_interior_H2_constant {n : ℕ}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b →
      ∀ U : WkpSpaceOn n 1 2 Ω,
        (∀ v : Wkp0SpaceOn n 1 2 Ω,
          Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
            (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) →
      ∃ (f : DerivLp n 2 Ω) (W : WkpSpaceOn n 2 2 V),
        ((f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
          fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x), gradient b x⟫_ℝ) ∧
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U ∧
        ‖W‖ ≤ K * (‖U‖ + ‖f‖) ∧
        (∑ i : Fin n, ∑ j : Fin n, ‖W.val (pairDerivIndex n i j)‖) ≤
          K * (‖wkpGradientCLM U‖ + ‖f‖) := by
  let θ : ℝ := cappedLowerConstant p 1 ε L
  let Λ : NNReal := (cappedUpperConstant p 1 ε L).toNNReal
  have hθ : 0 < θ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  obtain ⟨K, hK, hreg⟩ := PDE.Elliptic.Regularity.Quasilinear.exists_interior_H2_of_gradientDensity
    hΩ hΩb hV hVc hVΩ hθ Λ
  refine ⟨K, hK, ?_⟩
  intro b hb hbc U hweak
  obtain ⟨f, hf, heq⟩ := exists_unweighted_capped_equation p ε L hp hε hL b hb hbc U hweak
  have hF2 : ContDiff ℝ 2 (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (cappedEnergyDensity_contDiff p 1 ε L hε hL).of_le (by simp)
  have heq' (v : Wkp0SpaceOn n 1 2 Ω) :
      (∫ x, ⟪gradient (cappedEnergyDensity p 1 ε L) (wkpGradientCLM U x),
        wkpGradientCLM (v : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) =
        ∫ x, f x * baseCoordCLM v x ∂domainMeasure n Ω := by
    simpa only [gradient_cappedEnergyDensity p 1 ε L hε hL, baseCoordCLM_apply, wkpBaseCoordinateCLM_apply] using! (heq v).2
  obtain ⟨W, hW, hnorm, hsecond, _⟩ := hreg (cappedEnergyDensity p 1 ε L) hF2
    (cappedEnergyDensity_hessian_norm_le p 1 ε L hp (by norm_num) hε hL)
    (fun z ξ => (cappedEnergyHessian_global_bounds p 1 ε L hp (by norm_num) hε hL z ξ).1)
    U f heq'
  exact ⟨f, W, hf, hW, hnorm, hsecond⟩

theorem exists_capped_H1_Dirichlet_solution_with_local_H2 {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (G : WkpSpaceOn n 1 2 Ω) :
    ∃ U : WkpSpaceOn n 1 2 Ω,
      U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
      (∀ v : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω) = 0) ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V),
        IsCompact (closure V) → ∀ hVΩ : closure V ⊆ Ω,
        ∃ W : WkpSpaceOn n 2 2 V,
          lowerOrderCLM (by omega : 1 ≤ 2) W =
            restrictCLM hV.measurableSet (subset_closure.trans hVΩ) U := by
  have hb' : ContDiff ℝ ∞ b := hb
  obtain ⟨M, _, _, _, hbound⟩ := smooth_compact_scalar_and_gradient_bounds b hb' hbc
  let c : ℝ := Real.exp (-M)
  let C : ℝ := Real.exp M
  have hc : 0 < c := Real.exp_pos _
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hlo : ∀ᵐ x ∂domainMeasure n Ω, c ≤ Real.exp (b x) := Eventually.of_forall (fun x => by
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound x).1).1)
  have hup : ∀ᵐ x ∂domainMeasure n Ω, Real.exp (b x) ≤ C := Eventually.of_forall (fun x => by
    exact Real.exp_le_exp.mpr (abs_le.mp (hbound x).1).2)
  obtain ⟨U, htrace, _, hweak⟩ := exists_weighted_capped_weak_Dirichlet_solution hn hΩb p hp
    (fun x => Real.exp (b x)) hb.exp.continuous.measurable c C hc hC hlo hup ε L hε hL G
  refine ⟨U, htrace, hweak, ?_⟩
  intro V hV hVc hVΩ
  obtain ⟨_, _, hreg⟩ := exists_weighted_capped_interior_H2_constant hΩ hΩb hV hVc hVΩ p ε L hp hε hL
  obtain ⟨_, W, _, hW, _, _⟩ := hreg b hb hbc U hweak
  exact ⟨W, hW⟩


end WeightedCalderon.CriticalRegularity
