module

public import TraceToGraph
public import WeightedGraphFlux
public import WeakDirichletUniqueness

/-!
# Actual weak weighted Dirichlet existence for every real p>1

The solution is an actual scalar function with an actual distributional weak
gradient. Its zero-trace difference is the actual simultaneous C∞ closure.
The weighted graph minimiser supplies existence; both directions of the
graph/representative bridge ensure that every actual admissible zero-trace
test is covered by the weak equation. The coefficient is spatially variable.

This establishes the quotient-trace forward problem. Identifying that trace
with the geometric fractional boundary trace remains a separate theorem.
Author: Codex AI. No human review is asserted.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

theorem HasWeakGradient.add {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : HasWeakGradient Ω u g) (hv : HasWeakGradient Ω v h) :
    HasWeakGradient Ω (fun x => u x + v x) (fun x => g x + h x) := by
  intro φ w
  obtain ⟨hu₁, hu₂, hueq⟩ := hu φ w
  obtain ⟨hv₁, hv₂, hveq⟩ := hv φ w
  refine ⟨?_, ?_, ?_⟩
  · apply (hu₁.add hv₁).congr
    exact Eventually.of_forall (fun x => by simp only [Pi.add_apply, add_mul])
  · apply (hu₂.add hv₂).congr
    exact Eventually.of_forall (fun x => by simp only [Pi.add_apply, inner_add_left, add_mul])
  · simp only [add_mul, inner_add_left]
    rw [integral_add hu₁ hv₁, integral_add hu₂ hv₂, hueq, hveq]
    ring

theorem MemW1p.add {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : MemW1p Ω p u g) (hv : MemW1p Ω p v h) :
    MemW1p Ω p (fun x => u x + v x) (fun x => g x + h x) :=
  ⟨hu.value_memLp.add hv.value_memLp, hu.gradient_memLp.add hv.gradient_memLp,
    hu.weakGradient.add hv.weakGradient⟩

theorem hasZeroTrace_congr_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    {u v : Space n → ℝ} {g h : Space n → Space n}
    (hu : u =ᵐ[domainMeasure Ω] v) (hg : g =ᵐ[domainMeasure Ω] h)
    (hz : HasZeroTrace Ω p u g) : HasZeroTrace Ω p v h := by
  obtain ⟨φ, hφu, hφg⟩ := hz
  refine ⟨φ, ?_, ?_⟩
  · have heq (k : ℕ) : eLpNorm (fun x => φ k x - v x) (ENNReal.ofReal p) (domainMeasure Ω) =
        eLpNorm (fun x => φ k x - u x) (ENNReal.ofReal p) (domainMeasure Ω) := by
      apply eLpNorm_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    simp_rw [heq]
    exact hφu
  · have heq (k : ℕ) :
        eLpNorm (fun x => gradient (φ k : Space n → ℝ) x - h x) (ENNReal.ofReal p) (domainMeasure Ω) =
          eLpNorm (fun x => gradient (φ k : Space n → ℝ) x - g x) (ENNReal.ofReal p) (domainMeasure Ω) := by
      apply eLpNorm_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    simp_rw [heq]
    exact hφg

set_option maxHeartbeats 600000 in
/-- The actual weighted weak Dirichlet solution exists in every actual
Sobolev quotient-trace class. Every variational test in `IsWeakSolution` is
covered, not only the initial smooth test graphs. -/
theorem exists_weakDirichlet_of_boundedWeight {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (C c : ℝ) (hc : 0 < c)
    (hupper : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (hlower : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (u₀ : Space n → ℝ) (g₀ : Space n → Space n) (h₀ : MemW1p D.carrier p u₀ g₀) :
    ∃ (u : Space n → ℝ) (g : Space n → Space n),
      IsWeakSolution D.carrier p γ u g ∧ SameTrace D.carrier p u u₀ g g₀ := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hΩ : (volume : Measure (Space n)) (D.carrier : Set (Space n)) ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure)
      (D.bounded.isCompact_closure.measure_lt_top (μ := (volume : Measure (Space n)))))
  have hgLp : MemLp g₀ (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space n))) :=
    h₀.gradient_memLp
  let G : Lp (Space n) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space n))) :=
    hgLp.toLp g₀
  obtain ⟨U, _, _, hstation⟩ := DirichletGraph.exists_coefficient_minimizer
    (μ := (volume : Measure (Space n))) (Ω := (D.carrier : Set (Space n)))
    hΩ hp D.bounded γ C c hc hupper hlower hγm G
  let u : Space n → ℝ := fun x => graphValue U x + u₀ x
  let g : Space n → Space n := fun x => graphGradient U x + g₀ x
  have hmem : MemW1p D.carrier p u g := (graph_memW1p hp U).add h₀
  have hrU : (fun x => graphGradient U x) =ᵐ[domainMeasure D.carrier]
      fun x => PLap.dualE (Space n) (W1p0.gradL U x) := DirichletGraph.coeFn_vectorGradient U
  have hG : (G : Space n → Space n) =ᵐ[domainMeasure D.carrier] g₀ := hgLp.coeFn_toLp
  refine ⟨u, g, ⟨hp, hmem, ?_⟩, ?_⟩
  · intro φ h hφ htrace
    obtain ⟨V, _, hV⟩ := hasZeroTrace_exists_graph hp hφ htrace
    have hrV : (fun x => graphGradient V x) =ᵐ[domainMeasure D.carrier]
        fun x => PLap.dualE (Space n) (W1p0.gradL V x) := DirichletGraph.coeFn_vectorGradient V
    obtain ⟨hi, hz⟩ := hstation V
    have hdensity : fluxPairDensity p γ g h =ᵐ[domainMeasure D.carrier]
        DirichletGraph.coefficientFlux γ U G V := by
      filter_upwards [hrU, hrV, hG, hV] with x hUx hVx hGx hx
      have htest : h x = PLap.dualE (Space n) (W1p0.gradL V x) := hx.symm.trans hVx
      change γ x * ‖graphGradient U x + g₀ x‖ ^ (p - 2) *
          ⟪graphGradient U x + g₀ x, h x⟫_ℝ =
        γ x * ‖PLap.dualE (Space n) (W1p0.gradL U x) + G x‖ ^ (p - 2) *
          ⟪PLap.dualE (Space n) (W1p0.gradL U x) + G x,
            PLap.dualE (Space n) (W1p0.gradL V x)⟫_ℝ
      have hvec : graphGradient U x + g₀ x = PLap.dualE (Space n) (W1p0.gradL U x) + G x :=
        congrArg₂ (fun a b : Space n => a + b) hUx hGx.symm
      exact congrArg₂ (fun a b : Space n => γ x * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ) hvec htest
    refine ⟨hi.congr hdensity.symm, ?_⟩
    exact (integral_congr_ae hdensity).trans hz
  · obtain ⟨φ, hφu, hφg⟩ := graph_hasZeroTrace hp U
    refine ⟨φ, ?_, ?_⟩
    · simpa only [u, add_sub_cancel_right] using hφu
    · simpa only [g, add_sub_cancel_right] using hφg

/-- Actual forward existence under the manuscript's actual smooth positive
weight and bounded smooth domain assumptions, for every real p>1 and every
actual Sobolev extension of the prescribed quotient trace. -/
theorem exists_weakDirichlet_of_smoothWeight {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (u₀ : Space n → ℝ) (g₀ : Space n → Space n) (h₀ : MemW1p D.carrier p u₀ g₀) :
    ∃ (u : Space n → ℝ) (g : Space n → Space n),
      IsWeakSolution D.carrier p γ u g ∧ SameTrace D.carrier p u u₀ g g₀ := by
  obtain ⟨C, _, hupper⟩ := SmoothPositiveWeight.bounded_on_closure D hγ
  obtain ⟨c, hc, hlower⟩ := SmoothPositiveWeight.lower_bound_on_closure D hγ
  refine exists_weakDirichlet_of_boundedWeight D hn p hp γ C c hc ?_ ?_
    hγ.aestronglyMeasurable u₀ g₀ h₀
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact (le_abs_self (γ x)).trans (hupper x (subset_closure hx))
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hlower x (subset_closure hx)

end WeightedCalderon.WeakProblem

end
