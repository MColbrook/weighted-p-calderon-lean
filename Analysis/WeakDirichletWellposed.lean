module

public import WeakDirichletExistence

/-!
# Actual weak Dirichlet well-posedness in each quotient-trace class

The two graph/representative bridges prove that the actual zero-trace
approximation class is closed under subtraction. This establishes equality
of quotient traces for two extensions of the same datum. Actual forward
existence and the proved strict-monotonicity/Poincare uniqueness then give
one unique a.e. weak solution in every actual Sobolev quotient-trace class.

The geometric fractional boundary-trace identification remains separate.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

theorem hasZeroTrace_sub {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p v h)
    (huz : HasZeroTrace Ω p u g) (hvz : HasZeroTrace Ω p v h) :
    HasZeroTrace Ω p (fun x => u x - v x) (fun x => g x - h x) := by
  obtain ⟨U, hUu, hUg⟩ := hasZeroTrace_exists_graph hp hu huz
  obtain ⟨V, hVv, hVh⟩ := hasZeroTrace_exists_graph hp hv hvz
  have hval : graphValue (U - V) =ᵐ[domainMeasure Ω] fun x => u x - v x := by
    change (W1p0.fnL (U - V) : Space n → ℝ) =ᵐ[domainMeasure Ω] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (W1p0.fnL U) (W1p0.fnL V), hUu, hVv] with x hx hux hvx
    simp only [hx, Pi.sub_apply]
    change graphValue U x - graphValue V x = u x - v x
    rw [hux, hvx]
  have hgrad : graphGradient (U - V) =ᵐ[domainMeasure Ω] fun x => g x - h x := by
    change (DirichletGraph.vectorGradient (U - V) : Space n → Space n) =ᵐ[domainMeasure Ω] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (DirichletGraph.vectorGradient U) (DirichletGraph.vectorGradient V),
      hUg, hVh] with x hx hgx hhx
    simp only [hx, Pi.sub_apply]
    change graphGradient U x - graphGradient V x = g x - h x
    rw [hgx, hhx]
  exact hasZeroTrace_congr_ae hval hgrad (graph_hasZeroTrace hp (U - V))

/-- Two actual Sobolev representatives with the same extension datum have
the same actual quotient trace. This is proved from the genuine closure. -/
theorem sameTrace_of_same_extension {n : ℕ} [NeZero n]
    {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u v u₀ : Space n → ℝ} {g h g₀ : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p v h) (h₀ : MemW1p Ω p u₀ g₀)
    (hU : SameTrace Ω p u u₀ g g₀) (hV : SameTrace Ω p v u₀ h g₀) :
    SameTrace Ω p u v g h := by
  have hz := hasZeroTrace_sub hp (hu.sub h₀) (hv.sub h₀) hU hV
  apply hasZeroTrace_congr_ae (g := fun x => (g x - g₀ x) - (h x - g₀ x)) (h := fun x => g x - h x)
    (u := fun x => (u x - u₀ x) - (v x - u₀ x)) (v := fun x => u x - v x) _ _ hz
  · exact Eventually.of_forall (fun x => by abel)
  · exact Eventually.of_forall (fun x => by abel)

/-- For every real p>1 and every actual Sobolev quotient-trace datum, the
paper's smooth positive weight and domain assumptions give an actual weak
solution, unique up to a.e. equality of both its value and weak gradient. -/
theorem exists_unique_weakDirichlet_of_smoothWeight {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (u₀ : Space n → ℝ) (g₀ : Space n → Space n) (h₀ : MemW1p D.carrier p u₀ g₀) :
    ∃ (u : Space n → ℝ) (g : Space n → Space n),
      IsWeakSolution D.carrier p γ u g ∧ SameTrace D.carrier p u u₀ g g₀ ∧
      ∀ (v : Space n → ℝ) (h : Space n → Space n),
        IsWeakSolution D.carrier p γ v h → SameTrace D.carrier p v u₀ h g₀ →
          u =ᵐ[domainMeasure D.carrier] v ∧ g =ᵐ[domainMeasure D.carrier] h := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨u, g, hu, htrace⟩ := exists_weakDirichlet_of_smoothWeight D hn p hp γ hγ u₀ g₀ h₀
  refine ⟨u, g, hu, htrace, ?_⟩
  intro v h hv hvtrace
  apply weakDirichlet_unique_of_smoothWeight D hn hγ hu hv
  exact sameTrace_of_same_extension hp hu.2.1 hv.2.1 h₀ htrace hvtrace

end WeightedCalderon.WeakProblem

end
