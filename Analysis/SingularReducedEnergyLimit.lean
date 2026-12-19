module

public import SingularRecoveryUpper
public import LimitFromClusters

/-!
# Actual two-sided singular reduced energy limit

The nonlinear cost is the actual infimum over actual zero-trace Sobolev
competitors. Almost minimisers, proved weak compactness, the literal critical
set and the sharp quadratic lower bound give a finite-energy affine Sobolev
limit. Identification with the manuscript's H₀¹ form space and its background
regularity theorem remains a separate explicit bridge.
-/

@[expose] public section

set_option maxHeartbeats 1500000

noncomputable section

namespace WeightedCalderon.SingularRecovery

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [IsFiniteMeasure (μ.restrict Ω)]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_admissible_le_reduced_cost_cluster (c C ℓ : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hC : 0 ≤ C) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγlo : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ : Tendsto τ atTop (𝓝 0))
    (hcost : Tendsto (fun n => Recovery.reducedRemainderCost γ a G (τ n)) atTop (𝓝 ℓ)) :
    ∃ W : W1p0 (ENNReal.ofReal p) μ Ω, IsAdmissible γ a G W ∧ quadraticCost γ a G W ≤ ℓ := by
  classical
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ : ℕ → ℝ := fun n => (R n)⁻¹
  have hRpos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hδpos (n : ℕ) : 0 < δ n := inv_pos.mpr (hRpos n)
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [R]; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
  have hex (n : ℕ) : ∃ V : W1p0 (ENNReal.ofReal p) μ Ω,
      Recovery.competitorCost γ a G V (τ n) < Recovery.reducedRemainderCost γ a G (τ n) + δ n := by
    apply exists_lt_of_ciInf_lt
    change Recovery.reducedRemainderCost γ a G (τ n) < Recovery.reducedRemainderCost γ a G (τ n) + δ n
    linarith [hδpos n]
  choose V hV using hex
  have hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x := hγlo.mono fun _ hx => (lt_of_lt_of_le hc hx).le
  have hlo (n : ℕ) : Recovery.reducedRemainderCost γ a G (τ n) ≤ Recovery.competitorCost γ a G (V n) (τ n) :=
    Recovery.reducedRemainderCost_le hp γ a hγnonneg G (V n) (τ n)
  have hupperlim : Tendsto (fun n => Recovery.reducedRemainderCost γ a G (τ n) + δ n) atTop (𝓝 ℓ) := by
    simpa only [add_zero] using hcost.add hδzero
  have hVlim : Tendsto (fun n => Recovery.competitorCost γ a G (V n) (τ n)) atTop (𝓝 ℓ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hcost hupperlim
      (Eventually.of_forall hlo) (Eventually.of_forall (fun n => (hV n).le))
  have hcostsmall := hcost.eventually (eventually_lt_nhds (show ℓ < ℓ + 1 by linarith))
  have hδsmall := hδzero.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  have hτsmall : ∀ᶠ n in atTop, |τ n| ≤ 1 := by
    have ht := hτ.abs.eventually (eventually_lt_nhds (show |(0 : ℝ)| < 1 by norm_num))
    exact ht.mono fun _ hx => hx.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hcostsmall.and hδsmall).and hτsmall)
  let φ : ℕ → ℕ := fun n => n + N
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right h N
  have hbound (n : ℕ) : Recovery.competitorCost γ a G (V (φ n)) (τ (φ n)) ≤ max 0 (ℓ + 2) := by
    have hNn := hN (φ n) (show N ≤ φ n by dsimp [φ]; omega)
    calc
      _ ≤ Recovery.reducedRemainderCost γ a G (τ (φ n)) + δ (φ n) := (hV (φ n)).le
      _ ≤ ℓ + 2 := by linarith [hNn.1.1, hNn.1.2]
      _ ≤ max 0 (ℓ + 2) := le_max_right _ _
  exact exists_admissible_le_cost_limit c C (max 0 (ℓ + 2)) ℓ hp hp2 hc hC hΩb γ a hγm hγlo hγhi ha G
    (fun n => τ (φ n)) (fun n => hτne (φ n))
    (fun n => (hN (φ n) (show N ≤ φ n by dsimp [φ]; omega)).2)
    (hτ.comp hφ.tendsto_atTop) (fun n => V (φ n)) hbound (hVlim.comp hφ.tendsto_atTop)

/-- The actual singular nonlinear reduced cost converges two-sided to the
literal finite-quadratic-energy infimum in its original Sobolev trace class. -/
theorem tendsto_reducedRemainderCost_singular (c C : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hC : 0 ≤ C) (hΩb : Bornology.IsBounded Ω)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγlo : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (hγhi : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) (hex : ∃ V, IsAdmissible γ a G V) :
    Tendsto (Recovery.reducedRemainderCost γ a G) (𝓝[≠] 0) (𝓝 (reducedQuadraticCost γ a G)) := by
  let A := reducedQuadraticCost γ a G
  have hγpos : ∀ᵐ x ∂μ.restrict Ω, 0 < γ x := hγlo.mono fun _ hx => lt_of_lt_of_le hc hx
  have hupper (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, Recovery.reducedRemainderCost γ a G t < A + ε :=
    reducedRemainder_singular_eventual_upper hp hp2 γ a hγm hγpos ha.aestronglyMeasurable G hex ε hε
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 ≤ Recovery.reducedRemainderCost γ a G t ∧
      Recovery.reducedRemainderCost γ a G t ≤ A + 1 := by
    filter_upwards [hupper 1 zero_lt_one] with t ht
    exact ⟨Recovery.reducedRemainderCost_nonneg hp γ a (hγpos.mono fun _ hx => hx.le) G t, ht.le⟩
  have hlower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, A - ε < Recovery.reducedRemainderCost γ a G t := by
    apply eventual_lower_of_cluster_bound (Recovery.reducedRemainderCost γ a G) A (A + 1) hbound ?_ ε hε
    intro τ hτne hτ ℓ hcost
    obtain ⟨W, hW, hQW⟩ := exists_admissible_le_reduced_cost_cluster c C ℓ hp hp2 hc hC hΩb γ a hγm hγlo hγhi ha
      G τ hτne hτ hcost
    exact (reducedQuadraticCost_le hp γ a (hγpos.mono fun _ hx => hx.le) G W hW).trans hQW
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hlower ε hε, hupper ε hε] with t htlo hthi
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end WeightedCalderon.SingularRecovery

end
