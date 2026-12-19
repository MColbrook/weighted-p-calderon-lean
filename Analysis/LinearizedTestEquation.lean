module

public import LinearizedWeakForm
public import PDEAtlasTraceBridge

/-! A literal original-tensor equation on genuine compact smooth tests
implies the actual operator-valued H10 weak equation. The extension to
all tests uses the proved smooth-test density in the real Sobolev graph.
PDEAtlas density and L2 load maps are reused under Apache-2.0.
New bridge: Codex AI. -/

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

 theorem testFunction_gradient_ae (hV : IsOpen V) (φ : TestFunctionOn n V) :
    (wkpGradientCLM (testFunctionToH10 φ : H¹(V)) : Space n → Space n)
      =ᵐ[SobolevSpace.domainMeasure n V] gradient φ.1.toFun := by
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure n V, ∀ i : Fin n,
      derivCoordCLM i (testFunctionToH10 φ) x = PDE.partialDeriv i φ.1.toFun x := by
    apply ae_all_iff.mpr
    intro i
    exact derivCoordCLM_testFunction_apply_ae i φ
  filter_upwards [gradientCLM_apply_ae (testFunctionToH10 φ), hrows] with x hx hrow
  ext i
  exact (hx i).trans ((hrow i).trans (PDE.gradient_apply_eq_partialDeriv φ.1.toFun x i).symm)

 theorem interior_weak_of_tested_tensor (hV : IsOpen V)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (A : Fin n → Fin n → DerivLp n ∞ V)
    (hA : ∀ i j, (A i j : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V]
      coefficient p γ a i j)
    (F : DerivLp n 2 V) (u : H¹(V))
    (htest : ∀ φ : TestFunctionOn n V,
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) =
        ∫ x, F x * φ.1.toFun x ∂SobolevSpace.domainMeasure n V) :
    IsInteriorWeakDivergenceSolution A F u := by
  refine ⟨hV, fun v => ?_⟩
  refine congrFun ((denseRange_testFunctionToH10Linear (n := n) (Ω := V)).equalizer
    (interiorVariableCoeffForm (multiplicationCoefficientOperator A) u).continuous
    (loadFunctional F).continuous (funext fun φ => ?_)) v
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A) u
      (testFunctionToH10 φ) = loadFunctional F (testFunctionToH10 φ)
  rw [(interior_form_eq_tensor p γ a A hA u (testFunctionToH10 φ)).2,
    loadFunctional_apply, inner_base_testFunction_eq_integral]
  calc
    _ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V := by
      apply integral_congr_ae
      filter_upwards [testFunction_gradient_ae hV φ] with x hx
      rw [hx]
    _ = _ := htest φ

end WeightedCalderon.LinearizedLocal

end
