module

public import CappedWeightedWeak
public import NativeEquationScaling

/-! Actual sign symmetry of the canonical capped weak Dirichlet problem.
The constitutive norm-square base is even, so the true flux is odd.
Native CLM representatives, integrability, the literal all-H10 equation,
affine zero trace and genuine gradient cap are transported to the
negative state. No signed PDE/trace/gradient certificate is assumed.
Codex AI; reuses Mathlib Lp/group calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

theorem cappedRegularizedFlux_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p γ ε L : ℝ) (z : E) :
    cappedRegularizedFlux p γ ε L (-z)= -cappedRegularizedFlux p γ ε L z := by
  simp only [cappedRegularizedFlux,cappedGradientBase,norm_neg,smul_neg]

theorem nativeCappedFluxPair_neg_state_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (γ : EuclideanSpace ℝ (Fin n) → ℝ) (ε L : ℝ)
    (U : WkpSpaceOn n 1 2 Ω) (V : H10SpaceOn n Ω) :
    nativeCappedFluxPair p γ ε L (-U) V
      =ᵐ[domainMeasure n Ω] fun x => -nativeCappedFluxPair p γ ε L U V x := by
  filter_upwards [Lp.coeFn_neg (wkpGradientCLM U)] with x hx
  simp only [nativeCappedFluxPair,map_neg]
  rw [hx,Pi.neg_apply,cappedRegularizedFlux_neg,inner_neg_left]

theorem native_capped_weak_equation_neg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : ℝ) (γ : EuclideanSpace ℝ (Fin n) → ℝ) (ε L : ℝ)
    (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ V : H10SpaceOn n Ω,
      Integrable (nativeCappedFluxPair p γ ε L U V) (domainMeasure n Ω) ∧
      (∫ x,nativeCappedFluxPair p γ ε L U V x ∂domainMeasure n Ω)=0) :
    ∀ V : H10SpaceOn n Ω,
      Integrable (nativeCappedFluxPair p γ ε L (-U) V) (domainMeasure n Ω) ∧
      (∫ x,nativeCappedFluxPair p γ ε L (-U) V x ∂domainMeasure n Ω)=0 := by
  intro V
  have heq := nativeCappedFluxPair_neg_state_ae p γ ε L U V
  refine ⟨(hweak V).1.neg.congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_neg,(hweak V).2,neg_zero]

theorem native_affine_trace_neg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U G : WkpSpaceOn n 1 2 Ω)
    (htrace : U-G∈wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω)) :
    (-U)-(-G)∈wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) := by
  have heq : (-U)-(-G)=-(U-G) := by abel
  rw [heq]
  exact Submodule.neg_mem _ htrace

theorem native_gradient_cap_neg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (U : WkpSpaceOn n 1 2 Ω) (N : ℝ)
    (hcap : ∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤N) :
    ∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM (-U) x‖≤N := by
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (wkpGradientCLM U),hcap] with x hx hc
  simpa only [hx,Pi.neg_apply,norm_neg] using hc

theorem native_datum_base_neg_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (G : WkpSpaceOn n 1 2 Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] f) :
    (wkpBaseCoordinateCLM (-G) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => -f x := by
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (wkpBaseCoordinateCLM G),hG] with x hx hg
  simpa only [Pi.neg_apply,hg] using hx

end WeightedCalderon.CriticalRegularity
