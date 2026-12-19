module

public import LinearizedEllipticCoefficients

/-! The genuine bounded scalar coefficient graphs induce exactly the
original Frechet-tensor weak form on H1 states and actual H10 tests.
Integrability follows from the actual L2 multiplication operators;
no weak-form identification is a premise. Reuse: PDEAtlas variational
coordinate/multiplier API (Apache-2.0), Mathlib L2 pairing and finite
integrals. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} {V : Set (Space n)}

 theorem matrix_bilinear (L : Space n →L[ℝ] Space n) (u v : Space n) :
    (∑ i, ∑ j, L (EuclideanSpace.single j (1 : ℝ)) i * u j * v i) =
      ⟪L u,v⟫_ℝ := by
  have hi : ⟪L u,v⟫_ℝ = ∑ i, L u i * v i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [NonlinearRegularity.clm_apply_eq_matrix_sum L u i, Finset.sum_mul]

 theorem interior_term_integral
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (u : H¹(V)) (v : H¹₀(V)) (i j : Fin n) :
    Integrable (fun x => A i j x * wkpCoordinateCLM (singleDerivIndex n j) u x *
      derivCoordCLM i v x) (SobolevSpace.domainMeasure n V) ∧
      ⟪multiplicationCoefficientOperator A i j
          (wkpCoordinateCLM (singleDerivIndex n j) u), derivCoordCLM i v⟫_ℝ =
        ∫ x, A i j x * wkpCoordinateCLM (singleDerivIndex n j) u x * derivCoordCLM i v x
          ∂SobolevSpace.domainMeasure n V := by
  have heq : (fun x => ⟪multiplicationCoefficientOperator A i j
      (wkpCoordinateCLM (singleDerivIndex n j) u) x, derivCoordCLM i v x⟫_ℝ)
        =ᵐ[SobolevSpace.domainMeasure n V]
      fun x => A i j x * wkpCoordinateCLM (singleDerivIndex n j) u x * derivCoordCLM i v x := by
    filter_upwards [multiplicationCoefficientOperator_apply_ae A i j
      (wkpCoordinateCLM (singleDerivIndex n j) u)] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae heq

 theorem interior_form_eq_tensor
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j, (A i j : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V]
      coefficient p γ a i j)
    (u : H¹(V)) (v : H¹₀(V)) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
      wkpGradientCLM (v : H¹(V)) x⟫_ℝ) (SobolevSpace.domainMeasure n V) ∧
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
        ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
          wkpGradientCLM (v : H¹(V)) x⟫_ℝ ∂SobolevSpace.domainMeasure n V := by
  classical
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n V, ∀ i j : Fin n,
      A i j x = coefficient p γ a i j x := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hA i j
  have heq : (fun x => ∑ i, ∑ j, A i j x *
      wkpCoordinateCLM (singleDerivIndex n j) u x * derivCoordCLM i v x)
        =ᵐ[SobolevSpace.domainMeasure n V]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        wkpGradientCLM (v : H¹(V)) x⟫_ℝ := by
    filter_upwards [hrows, wkpGradientCLM_apply_ae u,
      wkpGradientCLM_apply_ae (v : H¹(V))] with x hx hu hv
    calc
      _ = ∑ i, ∑ j, coefficient p γ a i j x * (wkpGradientCLM u x) j *
          (wkpGradientCLM (v : H¹(V)) x) i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hx i j, hu j, hv i]
        rfl
      _ = _ := matrix_bilinear _ _ _
  have hint (i j : Fin n) := (interior_term_integral A u v i j).1
  have hsum := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint i j
  refine ⟨hsum.congr heq, ?_⟩
  rw [interiorVariableCoeffForm_apply, ← integral_congr_ae heq,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => (interior_term_integral A u v i j).2

end WeightedCalderon.LinearizedLocal

end
