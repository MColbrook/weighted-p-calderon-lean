module

public import ReflexiveWeakCompactness
public import SingularLpCoercivity
public import WeightedDirichletGraph
public import CriticalSetDecay
public import CriticalSupport

/-!
# Actual singular weak compactness in the zero-trace Sobolev graph

The actual nonlinear costs bound the actual Lp gradients. Quantitative
Poincare bounds the actual zero-trace graph, whose proved reflexivity gives
a genuine weak ultrafilter limit in that same graph. Thus the actual affine
trace class is preserved without a perturbed-gradient regularity premise.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.SingularCompactness

open EllipticPdes Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_graph_weak_limit_of_bounded_cost (c M : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hc : 0 < c) (hΩ : μ Ω ≠ ∞)
    (hΩb : Bornology.IsBounded Ω) (γ : E → ℝ) (a : E → E)
    (hγ : ∀ᵐ x ∂μ.restrict Ω, c ≤ γ x) (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (τ : ℕ → ℝ) (hτne : ∀ n, τ n ≠ 0) (hτ1 : ∀ n, |τ n| ≤ 1)
    (V : ℕ → W1p0 (ENNReal.ofReal p) μ Ω)
    (hFi : ∀ n, Integrable (fun x => secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (V n)) x)) (μ.restrict Ω))
    (hbound : ∀ n, (∫ x, secondRemainder p (γ x) (τ n) (a x)
      ((G + DirichletGraph.vectorGradient (V n)) x) ∂μ.restrict Ω) ≤ M) :
    ∃ (W : W1p0 (ENNReal.ofReal p) μ Ω) (U : Ultrafilter ℕ),
      (U : Filter ℕ) ≤ atTop ∧
      ∀ ell : StrongDual ℝ (Lp E (ENNReal.ofReal p) (μ.restrict Ω)),
        Tendsto (fun n => ell (G + DirichletGraph.vectorGradient (V n))) (U : Filter ℕ)
          (𝓝 (ell (G + DirichletGraph.vectorGradient W))) := by
  let b : ℕ → Lp E (ENNReal.ofReal p) (μ.restrict Ω) := fun n => G + DirichletGraph.vectorGradient (V n)
  let B : ℝ := 1 + max 0 ((∫ x, ‖a x‖ ^ p ∂μ.restrict Ω) + singularLpConstant p c * M)
  have hbnorm : ∀ n, ‖b n‖ ≤ B :=
    singular_sequence_Lp_norm_bound c M hp hp2 hc γ a hγ ha τ hτne hτ1 b hFi hbound
  obtain ⟨K, hK, hP⟩ := DirichletGraph.exists_norm_poincare (μ := μ) hp hΩb
  have hVnorm (n : ℕ) : ‖V n‖ ≤ K * (B + ‖G‖) := by
    have hgrad : DirichletGraph.vectorGradient (V n) = b n - G := by dsimp [b]; abel
    have hgradbound : ‖DirichletGraph.vectorGradient (V n)‖ ≤ B + ‖G‖ := by
      rw [hgrad]
      exact (norm_sub_le _ _).trans (by linarith [hbnorm n])
    have h := hP (V n)
    rw [← DirichletGraph.norm_vectorGradient (V n)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hgradbound hK.le)
  have hX : Analysis.IsReflexive (W1p0 (ENNReal.ofReal p) μ Ω) :=
    isReflexive_W1p0 (p := ENNReal.ofReal p) (μ := μ) (Ω := Ω) hΩ
      (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  obtain ⟨W, _, U, hU, hweak⟩ := ReflexiveWeak.exists_ultrafilter_tendsto_weak (l := atTop) hX V
    (K * (B + ‖G‖)) (Eventually.of_forall hVnorm)
  refine ⟨W, U, hU, ?_⟩
  intro ell
  have heval := ReflexiveWeak.tendsto_evaluation hweak (ell.comp DirichletGraph.vectorGradient)
  have hsum := (tendsto_const_nhds (x := ell G)).add heval
  simpa only [map_add, ContinuousLinearMap.comp_apply] using hsum

end WeightedCalderon.SingularCompactness

end
