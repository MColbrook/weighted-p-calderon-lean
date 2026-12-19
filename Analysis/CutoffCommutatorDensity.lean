module

public import SupportedH10CutoffEquation
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Literal L2 commutator density for the actual zero-trace cutoff state.
The cutoff state is fixed by its genuine multiplication operator, rather
than supplied as a weak-coordinate witness. The forcing and all-H10
equation are constructed by the attributed PDEAtlas weak Leibniz and
integration-by-parts proof. New wrapper: Codex AI.
PDEAtlas commit 5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0. -/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions Sobolev ENNReal

namespace SobolevSpace.GraphSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (ℝ^n)}

def cutoffCommutatorExpression
    (A : Fin n → Fin n → W^{1,∞}(Ω)) (u : H¹₀(Ω))
    (f : DerivLp n 2 Ω) (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) (x : ℝ^n) : ℝ :=
  let B : Fin n → Fin n → ℝ := fun i j =>
    ((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) : DerivLp n ∞ Ω) x
  let dB : Fin n → Fin n → ℝ := fun i j =>
    ((A i j : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n i) : DerivLp n ∞ Ω) x
  ρ.toFun x * f x -
    (∑ i : Fin n, ∑ j : Fin n,
      B i j * derivCoordCLM j u x * PDE.iteratedPartialDeriv [i] ρ.toFun x) -
    (∑ i : Fin n, ∑ j : Fin n,
      (PDE.iteratedPartialDeriv [j] ρ.toFun x *
        (B i j * derivCoordCLM i u x + dB i j * baseCoordCLM u x) +
        PDE.iteratedPartialDeriv [i,j] ρ.toFun x * (B i j * baseCoordCLM u x)))

theorem exists_actual_cutoff_commutator
    (hΩ : IsOpen Ω) (A : Fin n → Fin n → W^{1,∞}(Ω))
    (u : H¹₀(Ω)) (f : DerivLp n 2 Ω) (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hu : ∀ v : H¹₀(Ω),
      (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ
          (((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
            DerivLp n ∞ Ω) • derivCoordCLM (n := n) (Ω := Ω) j u)
          (derivCoordCLM (n := n) (Ω := Ω) i (cutoffH10 hΩ ρ v))) =
        inner ℝ f (baseCoordCLM (n := n) (Ω := Ω) (cutoffH10 hΩ ρ v))) :
    ∃ g : DerivLp n 2 Ω,
      (g : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] cutoffCommutatorExpression A u f ρ ∧
      (tsupport ρ.toFun).indicator (g : ℝ^n → ℝ)
        =ᵐ[domainMeasure n Ω] (g : ℝ^n → ℝ) ∧
      IsWeakDivergenceSolution
        (fun i j => ((A i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
          DerivLp n ∞ Ω)) g (cutoffH10 hΩ ρ u) := by
  obtain ⟨w,hw,g,hg,hs,hweak⟩ :=
    exists_H10_cutoff_equation_of_cutoff_tests hΩ A u f ρ hu
  have hc : (baseCoordCLM (cutoffH10 hΩ ρ u) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ρ.toFun x * baseCoordCLM u x := by
    rw [baseCoordCLM_cutoffH10]
    filter_upwards [Lp.coeFn_lpSMul (r := 2)
      (testFunctionLpTop (n := n) (Ω := Ω) ρ) (baseCoordCLM u),
      testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ] with x hx hρ
    rw [hx,Pi.smul_apply',hρ,smul_eq_mul]
  have hwc : w = cutoffH10 hΩ ρ u := by
    apply Subtype.ext
    apply WkpSpaceOn.ext_of_base_ae hΩ
    exact hw.trans hc.symm
  subst w
  refine ⟨g,?_,hs,hweak⟩
  filter_upwards [hg] with x hx
  dsimp only [cutoffCommutatorExpression]
  exact hx

end SobolevSpace.GraphSpace
