module

public import SecondOrderBallCutoffs
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum

/-!
# Actual native infinity budgets for genuine second-order ball cutoffs

The actual derivative of the first test derivative is identified a.e.
with the literal second coordinate derivative. Actual infinity classes
then acquire the proved inverse-gap-squared norm bound. The constructed
cutoff has all its native budgets simultaneously on every measurable
ambient restriction, without finite-measure or supplied bound premises.
Reuse: pinned Lp representative/norm formulas and actual compact tests.
New proof: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem native_second_partial_test_ae {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i k : Fin n) :
    (partialTestFunctionLpTop (Ω := V)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] PDE.partialDeriv k (PDE.partialDeriv i η.toFun) := by
  have heq : (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η :
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)).toFun=
      PDE.partialDeriv i η.toFun := by
    funext x
    change (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η :
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) x=PDE.partialDeriv i η.toFun x
    rw [testFunction_lineDerivCLM_apply]
    rfl
  simpa only [PDE.iteratedPartialDeriv,heq] using
    partialTestFunctionLpTop_apply_ae (Ω := V)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k

theorem native_partial_test_norm_le_of_pointwise {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i : Fin n)
    {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ x,|PDE.partialDeriv i η.toFun x| ≤ D) :
    ‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D := by
  apply Lp.norm_top_le_of_ae_bound hD
  filter_upwards [partialTestFunctionLpTop_apply_ae (Ω := V) η i] with x hx
  rw [hx,Real.norm_eq_abs]
  exact hBound x

theorem native_second_partial_test_norm_le_of_pointwise {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i k : Fin n)
    {D : ℝ} (hD : 0 ≤ D) (hBound : ∀ x,|PDE.partialDeriv k (PDE.partialDeriv i η.toFun) x| ≤ D) :
    ‖partialTestFunctionLpTop (Ω := V)
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖ ≤ D := by
  apply Lp.norm_top_le_of_ae_bound hD
  filter_upwards [native_second_partial_test_ae (V := V) η i k] with x hx
  rw [hx,Real.norm_eq_abs]
  exact hBound x

theorem exists_ball_cutoffs_with_native_first_second_bounds {n : ℕ} :
    ∃ D1 D2 : ℝ,0 < D1 ∧ 0 < D2 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R : ℝ),0 < r → r < R →
      ∃ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ),
        tsupport η.toFun ⊆ ball z R ∧
        (∀ x ∈ closedBall z r,η.toFun x=1) ∧
        (∀ x,0 ≤ η.toFun x ∧ η.toFun x ≤ 1) ∧
        ∀ V : Set (EuclideanSpace ℝ (Fin n)),
          ‖testFunctionLpTop (Ω := V) η‖ ≤ 1 ∧
          (∀ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D1/(R-r)) ∧
          (∀ i k : Fin n,‖partialTestFunctionLpTop (Ω := V)
            (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) η) k‖ ≤ D2/(R-r)^2) := by
  obtain ⟨D1,D2,hD1,hD2,hCutoff⟩ := exists_ball_cutoffs_with_first_second_coordinate_bounds (n := n)
  refine ⟨D1,D2,hD1,hD2,?_⟩
  intro z r R hr hrR
  obtain ⟨η,hsupp,hone,hbound,hfirst,hsecond⟩ := hCutoff z r R hr hrR
  refine ⟨η,hsupp,hone,hbound,?_⟩
  intro V
  refine ⟨?_,?_,?_⟩
  · apply Lp.norm_top_le_of_ae_bound zero_le_one
    filter_upwards [testFunctionLpTop_apply_ae (Ω := V) η] with x hx
    rw [hx,Real.norm_eq_abs,abs_of_nonneg (hbound x).1]
    exact (hbound x).2
  · intro i
    exact native_partial_test_norm_le_of_pointwise η i (by positivity) (hfirst i)
  · intro i k
    exact native_second_partial_test_norm_le_of_pointwise η i k (by positivity) (hsecond i k)


end WeightedCalderon.CriticalRegularity
