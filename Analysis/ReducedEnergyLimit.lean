module

public import ReducedGammaLower
public import RecoveryUpper
public import LimitFromClusters

/-!
# Actual two-sided superquadratic reduced remainder limit

The nonlinear reduced cost is the actual infimum over actual zero-trace
Sobolev competitors. Almost minimisers are chosen from that infimum; their
integrability, weighted compactness, sharp lower bound and recovery upper
bound are all proved. This module does not assume differentiability of a
PDE solution map. Identification with a geometric boundary energy is a
separate Sobolev/trace bridge.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Recovery

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [IsFiniteMeasure (μ.restrict Ω)]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem affine_minimum_le_reduced_cost_cluster (C ℓ : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x) (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (hcost : Tendsto (fun n => reducedRemainderCost γ a G (τ n)) atTop (𝓝 ℓ)) :
    ‖WeightedCompletion.affineMinimizerMap C hp hC γ a hγm hγnonneg hγhi ha G‖ ^ 2 ≤ ℓ := by
  classical
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ : ℕ → ℝ := fun n => (R n)⁻¹
  have hRpos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hδpos (n : ℕ) : 0 < δ n := inv_pos.mpr (hRpos n)
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [R]; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
  have hex (n : ℕ) : ∃ U : W1p0 (ENNReal.ofReal p) μ Ω,
      competitorCost γ a G U (τ n) < reducedRemainderCost γ a G (τ n) + δ n := by
    apply exists_lt_of_ciInf_lt
    change reducedRemainderCost γ a G (τ n) < reducedRemainderCost γ a G (τ n) + δ n
    linarith [hδpos n]
  choose U hU using hex
  have hlo (n : ℕ) : reducedRemainderCost γ a G (τ n) ≤ competitorCost γ a G (U n) (τ n) :=
    reducedRemainderCost_le (by linarith) γ a hγnonneg G (U n) (τ n)
  have hupperlim : Tendsto (fun n => reducedRemainderCost γ a G (τ n) + δ n) atTop (𝓝 ℓ) := by
    simpa only [add_zero] using hcost.add hδzero
  have hUlim : Tendsto (fun n => competitorCost γ a G (U n) (τ n)) atTop (𝓝 ℓ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hcost hupperlim
      (Eventually.of_forall hlo) (Eventually.of_forall (fun n => (hU n).le))
  have hcostsmall := hcost.eventually (eventually_lt_nhds (show ℓ < ℓ + 1 by linarith))
  have hδsmall := hδzero.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcostsmall.and hδsmall)
  let φ : ℕ → ℕ := fun n => n + N
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right h N
  have hbound (n : ℕ) : competitorCost γ a G (U (φ n)) (τ (φ n)) ≤ max 0 (ℓ + 2) := by
    have hNn := hN (φ n) (show N ≤ φ n by dsimp [φ]; omega)
    calc
      _ ≤ reducedRemainderCost γ a G (τ (φ n)) + δ (φ n) := (hU (φ n)).le
      _ ≤ ℓ + 2 := by linarith [hNn.1, hNn.2]
      _ ≤ max 0 (ℓ + 2) := le_max_right _ _
  exact WeightedCompletion.affine_minimum_le_cost_limit C (max 0 (ℓ + 2)) ℓ hp hC
    (le_max_left _ _) γ a hγm hγnonneg hγhi hγpos ha G (fun n => τ (φ n))
    (fun n => hτne (φ n)) (hτ.comp hφ.tendsto_atTop) (fun n => U (φ n)) hbound
    (hUlim.comp hφ.tendsto_atTop)

/-- The literal Sobolev infimum of exact nonlinear second remainders has
the actual weighted affine minimum as its two-sided punctured limit. -/
theorem tendsto_reducedRemainderCost (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x) (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    Tendsto (reducedRemainderCost γ a G) (𝓝[≠] 0)
      (𝓝 (‖WeightedCompletion.affineMinimizerMap C hp hC γ a hγm hγnonneg hγhi ha G‖ ^ 2)) := by
  let A : ℝ := ‖WeightedCompletion.affineMinimizerMap C hp hC γ a hγm hγnonneg hγhi ha G‖ ^ 2
  have hupper (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, reducedRemainderCost γ a G t < A + ε :=
    reducedRemainder_eventual_upper C hp hC γ a hγm hγnonneg hγhi hγpos ha G ε hε
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 ≤ reducedRemainderCost γ a G t ∧
      reducedRemainderCost γ a G t ≤ A + 1 := by
    filter_upwards [hupper 1 zero_lt_one] with t ht
    exact ⟨reducedRemainderCost_nonneg (by linarith) γ a hγnonneg G t, ht.le⟩
  have hlower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, A - ε < reducedRemainderCost γ a G t := by
    apply eventual_lower_of_cluster_bound (reducedRemainderCost γ a G) A (A + 1) hbound ?_ ε hε
    intro τ hτne hτ ℓ hcost
    exact affine_minimum_le_reduced_cost_cluster C ℓ hp hC γ a hγm hγnonneg hγhi hγpos ha G τ hτne hτ hcost
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hlower ε hε, hupper ε hε] with t htlo hthi
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end WeightedCalderon.Recovery

end
