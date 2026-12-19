module

public import CappedEnergyGrowth
public import WeightedMeasure
public import PDE.CalculusOfVariations.PrescribedBoundary

/-!
# Construct actual weighted capped variational Dirichlet approximants

The spatial coefficient remains the actual gamma. The genuine capped
potential has quadratic bounds with constructed constants, so the proved
prescribed-boundary direct method gives an actual H1 minimizer. Its energy
is proved integrable by the actual weighted L2 identity. Only the actual
boundary extension and coefficient bounds are inputs; no weak solution or
regularity certificate is supplied. This is a variational construction and
does not assert classical regularity of its minimizer.

Reuse: PDEAtlas Team's prescribed Sobolev boundary direct method, commit
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0; the project's proved
weighted measure/Lp maps and the original Mathlib authors.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def weightedCappedEnergy {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (γ : EuclideanSpace ℝ (Fin n) → ℝ) (ε L : ℝ) (U : WkpSpaceOn n 1 2 Ω) : ℝ :=
  ∫ x, γ x * cappedEnergyDensity p 1 ε L (wkpGradientCLM U x) ∂domainMeasure n Ω

theorem weightedCappedEnergy_integrable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : ℝ) (hupper : ∀ᵐ x ∂domainMeasure n Ω, γ x ≤ C)
    (hγm : AEStronglyMeasurable γ (domainMeasure n Ω))
    (hγp : ∀ᵐ x ∂domainMeasure n Ω, 0 ≤ γ x)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (U : WkpSpaceOn n 1 2 Ω) :
    Integrable (fun x => γ x * cappedEnergyDensity p 1 ε L (wkpGradientCLM U x)) (domainMeasure n Ω) := by
  let G := WeightedLp.toWeighted (domainMeasure n Ω) γ C hupper (wkpGradientCLM U)
  have hmem : MemLp (fun x => wkpGradientCLM U x) 2 (WeightedLp.weightMeasure (domainMeasure n Ω) γ) :=
    (Lp.memLp G).ae_eq (WeightedLp.coeFn_toWeighted (domainMeasure n Ω) γ C hupper (wkpGradientCLM U))
  exact (WeightedLp.integrable_weightMeasure_iff (domainMeasure n Ω) γ
    (fun x => cappedEnergyDensity p 1 ε L (wkpGradientCLM U x)) hγm hγp).mp
      (cappedEnergyDensity_integrable_of_memLp p 1 ε L hp (by norm_num) hε hL hmem)

theorem exists_weighted_capped_variational_minimizer {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (p : ℝ) (hp : 1 < p) (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hγm : Measurable γ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hlower : ∀ᵐ x ∂domainMeasure n Ω, c ≤ γ x)
    (hupper : ∀ᵐ x ∂domainMeasure n Ω, γ x ≤ C)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (G : WkpSpaceOn n 1 2 Ω) :
    ∃ U : WkpSpaceOn n 1 2 Ω,
      U - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) ∧
      Integrable (fun x => γ x * cappedEnergyDensity p 1 ε L (wkpGradientCLM U x)) (domainMeasure n Ω) ∧
      ∀ V : WkpSpaceOn n 1 2 Ω,
        V - G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) →
        weightedCappedEnergy p γ ε L U ≤ weightedCappedEnergy p γ ε L V := by
  let θ := cappedLowerConstant p 1 ε L
  let Λ : ℝ := (cappedUpperConstant p 1 ε L).toNNReal
  have hθ : 0 < θ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x z => γ x * cappedEnergyDensity p 1 ε L z
  have hFm : Measurable (Function.uncurry F) :=
    (hγm.comp measurable_fst).mul
      ((cappedEnergyDensity_contDiff p 1 ε L hε hL).continuous.measurable.comp measurable_snd)
  have hγp : ∀ᵐ x ∂domainMeasure n Ω, 0 ≤ γ x := hlower.mono (fun _ hx => hc.le.trans hx)
  have hconv : ∀ᵐ x ∂domainMeasure n Ω, ConvexOn ℝ univ (F x) := by
    filter_upwards [hγp] with x hx
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ s t hs ht hst
    have h := (cappedEnergyDensity_convex p 1 ε L hp (by norm_num) hε hL).2
      (mem_univ u) (mem_univ v) hs ht hst
    have hm := mul_le_mul_of_nonneg_left h hx
    change γ x * cappedEnergyDensity p 1 ε L (s • u + t • v) ≤
      s * (γ x * cappedEnergyDensity p 1 ε L u) + t * (γ x * cappedEnergyDensity p 1 ε L v)
    simpa only [smul_eq_mul, mul_add, mul_assoc, mul_left_comm] using hm
  have hlow : ∀ᵐ x ∂domainMeasure n Ω, ∀ z,
      (c * θ / 4) * ‖z‖ ^ (2 : ℝ) - (0 : ℝ) ≤ F x z := by
    filter_upwards [hlower, hγp] with x hx hx0
    intro z
    have hF := cappedEnergyDensity_quadratic_lower p 1 ε L hp (by norm_num) hε hL z
    have hm := mul_le_mul_of_nonneg_left hF hx0
    have hfactor : 0 ≤ (θ / 4) * ‖z‖ ^ 2 := mul_nonneg (div_nonneg hθ.le (by norm_num)) (sq_nonneg _)
    have hcγ := mul_le_mul_of_nonneg_right hx hfactor
    dsimp [F]
    rw [Real.rpow_two, sub_zero]
    dsimp [θ] at hcγ
    nlinarith
  have hup : ∀ᵐ x ∂domainMeasure n Ω, ∀ z,
      F x z ≤ (0 : ℝ) + (C * (Λ + 1)) * ‖z‖ ^ (2 : ℝ) := by
    filter_upwards [hupper, hγp] with x hx hx0
    intro z
    have hF := (le_abs_self (cappedEnergyDensity p 1 ε L z)).trans
      (cappedEnergyDensity_abs_quadratic_upper p 1 ε L hp (by norm_num) hε hL z)
    have hm := mul_le_mul_of_nonneg_left hF hx0
    have hfactor : 0 ≤ (Λ + 1) * ‖z‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hcγ := mul_le_mul_of_nonneg_right hx hfactor
    dsimp [F]
    rw [Real.rpow_two, zero_add]
    change γ x * cappedEnergyDensity p 1 ε L z ≤ γ x * ((Λ + 1) * ‖z‖ ^ 2) at hm
    simpa only [mul_assoc] using hm.trans hcγ
  obtain ⟨U, htrace, hmin⟩ := PDE.CalculusOfVariations.exists_minimizer_wkpGradientIntegral_prescribed_boundary
    (p := (2 : NNReal)) (by norm_num) hn hΩb hFm hconv (integrable_zero _ ℝ (domainMeasure n Ω)) (integrable_zero _ ℝ (domainMeasure n Ω))
    (by positivity : 0 < c * θ / 4) (by positivity : 0 ≤ C * (Λ + 1)) hlow hup G
  refine ⟨U, htrace, weightedCappedEnergy_integrable p hp γ C hupper hγm.aestronglyMeasurable hγp ε L hε hL U, ?_⟩
  exact hmin


end WeightedCalderon.CriticalRegularity
