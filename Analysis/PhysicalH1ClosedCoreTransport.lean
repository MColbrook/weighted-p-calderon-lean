module
public import PDE.Spaces.Sobolev.Variational.Spaces.H1
import Mathlib.Tactic
/-! Closed-core transport factored through a purely topological lemma,
so the kernel need not normalize concrete Sobolev operator structures
inside the closure argument. All closure and continuity premises are
genuine proved properties. Codex AI; Mathlib/PDEAtlas reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open SobolevSpace SobolevSpace.GraphSpace Set
open scoped Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem actual_continuous_core_transport
    {A B T : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A→B) (hf : Continuous f) (g : T→A)
    (S : Set B) (hS : IsClosed S)
    (hCore : ∀ t,f (g t)∈S) (u : A) (hu : u∈closure (range g)) :
    f u∈S := by
  exact closure_minimal (by rintro x ⟨t,rfl⟩; exact hCore t)
    (hS.preimage hf) hu

theorem actual_H1_CLM_preserves_H10_of_tests
    {n : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (P : H1SpaceOn n Ω₂→L[ℝ]H1SpaceOn n Ω₁)
    (hTest : ∀ φ : TestFunctionOn n Ω₂,
      P (testFunctionToH1 φ)∈
        (h10SubmoduleOn (n := n) (Ω := Ω₁)).toSubmodule)
    (u : H10SpaceOn n Ω₂) :
    P (u : H1SpaceOn n Ω₂)∈
      (h10SubmoduleOn (n := n) (Ω := Ω₁)).toSubmodule := by
  have hu : (u : H1SpaceOn n Ω₂)∈
      closure (range (testFunctionToH1 (n := n) (Ω := Ω₂))) :=
    H10SpaceOn.mem_closure_CcSmooth u
  exact actual_continuous_core_transport P P.continuous
    (testFunctionToH1 (n := n) (Ω := Ω₂))
    ((h10SubmoduleOn (n := n) (Ω := Ω₁)).toSubmodule : Set (H1SpaceOn n Ω₁))
    (h10SubmoduleOn (n := n) (Ω := Ω₁)).isClosed' hTest u hu

end WeightedCalderon.GreenSource
