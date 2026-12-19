module

public import CappedWeightedVariational
public import PDE.Analysis.MeasureTheory.Lp.IntegralDerivative

/-!
# The constructed weighted capped H1 minimizer satisfies the actual weak PDE

The first variation is differentiated along an actual L2 weak-gradient line.
Its integrability and derivative follow from the proved conjugate-growth
integral theorem, using the globally bounded actual capped flux derivative.
Every native H1-zero-trace direction is admissible. No smooth representative
of the unknown, PDE solver, or elliptic estimate is assumed.
Reuse: PDEAtlas Team's actual Lp first-variation theorem, pinned commit
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

def nativeCappedFluxPair {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (γ : EuclideanSpace ℝ (Fin n) → ℝ) (ε L : ℝ)
    (U : WkpSpaceOn n 1 2 Ω) (V : Wkp0SpaceOn n 1 2 Ω) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪cappedRegularizedFlux p (γ x) ε L (wkpGradientCLM U x),
    wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ

theorem capped_variational_minimizer_weak {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ) (hγm : Measurable γ)
    (C : ℝ) (hC : 0 ≤ C)
    (hupper : ∀ᵐ x ∂domainMeasure n Ω, γ x ≤ C)
    (hγp : ∀ᵐ x ∂domainMeasure n Ω, 0 ≤ γ x)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (G U : WkpSpaceOn n 1 2 Ω)
    (htrace : U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hmin : ∀ V : WkpSpaceOn n 1 2 Ω,
      V - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) →
        weightedCappedEnergy p γ ε L U ≤ weightedCappedEnergy p γ ε L V) :
    ∀ V : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p γ ε L U V) (domainMeasure n Ω) ∧
        (∫ x, nativeCappedFluxPair p γ ε L U V x ∂domainMeasure n Ω) = 0 := by
  intro V
  let Λ : ℝ := (cappedUpperConstant p 1 ε L).toNNReal
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x z => γ x * cappedEnergyDensity p 1 ε L z
  let dF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x z => γ x • innerSL ℝ (cappedRegularizedFlux p 1 ε L z)
  have hFm : Measurable (Function.uncurry F) :=
    (hγm.comp measurable_fst).mul
      ((cappedEnergyDensity_contDiff p 1 ε L hε hL).continuous.measurable.comp measurable_snd)
  have hdFm : Measurable (fun z : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => dF z.1 z.2.1 z.2.2) := by
    have h : Measurable (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        γ z.1 * ⟪cappedRegularizedFlux p 1 ε L z.2.1, z.2.2⟫_ℝ) :=
      (hγm.comp measurable_fst).mul
      ((((cappedRegularizedFlux_contDiff p 1 ε L hε hL).continuous.measurable.comp
        (measurable_fst.comp measurable_snd)).inner (measurable_snd.comp measurable_snd)))
    simpa only [dF, smul_apply, smul_eq_mul, innerSL_apply_apply] using h
  have hderiv : ∀ᵐ x ∂domainMeasure n Ω, ∀ z, HasFDerivAt (F x) (dF x z) z :=
    Eventually.of_forall (fun x z => (hasFDerivAt_cappedEnergyDensity p 1 ε L hε hL z).const_mul (γ x))
  have hgrowth : ∀ᵐ x ∂domainMeasure n Ω, ∀ z,
      ‖dF x z‖ ≤ (0 : ℝ) + (C * Λ) * ‖z‖ ^ ((2 : ENNReal).toReal - 1) := by
    filter_upwards [hupper, hγp] with x hx hx0
    intro z
    have hn : ‖innerSL ℝ (cappedRegularizedFlux p 1 ε L z)‖ = ‖cappedRegularizedFlux p 1 ε L z‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map _
    have hb := cappedRegularizedFlux_linear_growth p 1 ε L hp (by norm_num) hε hL z
    change ‖γ x • innerSL ℝ (cappedRegularizedFlux p 1 ε L z)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0, hn]
    norm_num only [ENNReal.toReal_ofNat, zero_add, Real.rpow_one]
    have h1 := mul_le_mul_of_nonneg_left hb hx0
    have hfactor : 0 ≤ Λ * ‖z‖ := mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hx hfactor
    change γ x * ‖cappedRegularizedFlux p 1 ε L z‖ ≤ γ x * (Λ * ‖z‖) at h1
    simpa only [mul_assoc] using h1.trans h2
  obtain ⟨_, hi, hd⟩ := (Lp.memLp (wkpGradientCLM U)).hasDerivAt_integral_of_deriv_growth
    (q := (2 : ENNReal)) (Lp.memLp (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω)))
    (by norm_num : (2 : ENNReal) ≠ ⊤) hFm hdFm hderiv (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (domainMeasure n Ω))
    hgrowth (weightedCappedEnergy_integrable p hp γ C hupper hγm.aestronglyMeasurable hγp ε L hε hL U)
  have hline (t : ℝ) : weightedCappedEnergy p γ ε L (U + t • (V : WkpSpaceOn n 1 2 Ω)) =
      ∫ x, F x (wkpGradientCLM U x + t • wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x)
        ∂domainMeasure n Ω := by
    unfold weightedCappedEnergy
    rw [map_add, map_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (wkpGradientCLM U) (t • wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω)),
      Lp.coeFn_smul t (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω))] with x hadd hsmul
    rw [hadd]
    simp only [Pi.add_apply, hsmul, Pi.smul_apply, F]
  have hlocal : IsLocalMin (fun t : ℝ => weightedCappedEnergy p γ ε L
      (U + t • (V : WkpSpaceOn n 1 2 Ω))) 0 := by
    apply Eventually.of_forall
    intro t
    have hmem : (U + t • (V : WkpSpaceOn n 1 2 Ω)) - G ∈
        wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) := by
      have heq : (U + t • (V : WkpSpaceOn n 1 2 Ω)) - G =
          (U - G) + t • (V : WkpSpaceOn n 1 2 Ω) := by abel
      rw [heq]
      exact (wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω)).toSubmodule.add_mem htrace
        ((wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω)).toSubmodule.smul_mem t V.property)
    simpa only [zero_smul, add_zero] using hmin (U + t • (V : WkpSpaceOn n 1 2 Ω)) hmem
  have hzero : (∫ x, dF x (wkpGradientCLM U x) (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x)
      ∂domainMeasure n Ω) = 0 := by
    apply hlocal.hasDerivAt_eq_zero
    convert hd using 1
    exact funext hline
  have heq : (fun x => dF x (wkpGradientCLM U x) (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x)) =
      nativeCappedFluxPair p γ ε L U V := by
    funext x
    simp only [dF, nativeCappedFluxPair, cappedRegularizedFlux,
      smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_smul, smul_eq_mul, one_mul]
    ring
  rw [← heq]
  exact ⟨hi, hzero⟩

theorem exists_weighted_capped_weak_Dirichlet_solution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hγm : Measurable γ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω, c ≤ γ x)
    (hupper : ∀ᵐ x ∂domainMeasure n Ω, γ x ≤ C)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (G : WkpSpaceOn n 1 2 Ω) :
    ∃ U : WkpSpaceOn n 1 2 Ω,
      U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
      (∀ V : WkpSpaceOn n 1 2 Ω,
        V - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) →
        weightedCappedEnergy p γ ε L U ≤ weightedCappedEnergy p γ ε L V) ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p γ ε L U V) (domainMeasure n Ω) ∧
          (∫ x, nativeCappedFluxPair p γ ε L U V x ∂domainMeasure n Ω) = 0 := by
  obtain ⟨U, htrace, _, hmin⟩ := exists_weighted_capped_variational_minimizer hn hΩb p hp γ hγm c C hc hC
    hlower hupper ε L hε hL G
  refine ⟨U, htrace, hmin, ?_⟩
  exact capped_variational_minimizer_weak p hp γ hγm C hC hupper
    (hlower.mono (fun _ hx => hc.le.trans hx)) ε L hε hL G U htrace hmin


end WeightedCalderon.CriticalRegularity
