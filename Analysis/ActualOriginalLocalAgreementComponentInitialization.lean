module

public import ActualRegularComponentBoundaryInitialization

/-!
# A boundary seed and source cap from genuine local original agreement

This auxiliary source/topology step uses the actual bounded nonempty smooth
domain and a local agreement statement at EVERY frontier point.  It chooses a
frontier point rather than asking for one, and calls the genuine connected
component/source-cap construction.  Agreement is retained on the initial
connected interior room and on its source cap; no agreement on the entire
regular component is inferred here.

Attribution: Mathlib's `nonempty_frontier_iff` and
`NormedSpace.unbounded_univ`; the reviewed
`exists_actual_boundary_regular_component_and_source_cap` construction.
This new adapter was authored by an AI agent.  Its statement/proof require a
separate independent review before final submission.
-/

@[expose] public section

namespace WeightedCalderon.GreenSource

open Set Metric TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open WeightedCalderon.Accessibility
open scoped ContDiff Topology

variable {m : ℕ}
local notation "X" => Space (m+1)

/-- Nonemptiness of the actual frontier follows from the actual domain. -/
theorem actual_smooth_bounded_domain_frontier_nonempty
    (D : SmoothBoundedDomain (m+1)) :
    (frontier (D.carrier : Set X)).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨D.nonempty, ?_⟩
  intro hD
  have hb : Bornology.IsBounded (Set.univ : Set X) := hD ▸ D.bounded
  exact NormedSpace.unbounded_univ ℝ X hb

/-- Source-only initialization from a local original agreement at every true
frontier point.  The coefficient functions and first scalar are arbitrary:
the local predicate can be supplied by either whole-map DN equality or the
full actual C2,alpha DN germ.  The second scalar is the SAME original C1
representative throughout. -/
theorem exists_actual_original_local_agreement_component_and_source_cap
    (D : SmoothBoundedDomain (m+1))
    (F1 F2 γ1 γ2 : X → ℝ) (hF2 : ContDiff ℝ 1 F2)
    (O : Set X) (hO : IsOpen O)
    (hΓO : frontier (D.carrier : Set X) ⊆ O)
    (hNonO : ∀ x∈O, gradient F2 x≠0)
    (hLocal : ∀ P∈frontier (D.carrier : Set X),
      ∃ W : Set X, IsOpen W ∧ P∈W ∧ W⊆O ∧
        IsConnected (W∩(D.carrier : Set X)) ∧
        EqOn F1 F2 (W∩(D.carrier : Set X)) ∧
        EqOn γ1 γ2 (W∩(D.carrier : Set X))) :
    ∃ (P : X) (W : Set X) (seed : X),
      P∈frontier (D.carrier : Set X) ∧ P∈O ∧
      IsOpen W ∧ P∈W ∧ W⊆O ∧
      IsConnected (W∩(D.carrier : Set X)) ∧
      EqOn F1 F2 (W∩(D.carrier : Set X)) ∧
      EqOn γ1 γ2 (W∩(D.carrier : Set X)) ∧
      seed∈W∩(D.carrier : Set X) ∧
      let C := connectedComponentIn
        ((D.carrier : Set X)∩{x | gradient F2 x≠0}) seed
      IsOpen C ∧ IsConnected C ∧ seed∈C ∧
        C⊆(D.carrier : Set X)∩{x | gradient F2 x≠0} ∧
        W∩(D.carrier : Set X)⊆C ∧ P∈closure C ∧
        C⊆boundaryJoinedRegular D.carrier (gradient F2)
          (frontier (D.carrier : Set X)) ∧
        ∃ (Kcap : Compacts X) (V : Set X),
          (Kcap : Set X)⊆W∩(D.carrier : Set X) ∧
          IsOpen V ∧ V.Nonempty ∧ seed∈V ∧ V⊆(Kcap : Set X) ∧
          EqOn F1 F2 (Kcap : Set X) ∧
          EqOn γ1 γ2 (Kcap : Set X) ∧
          EqOn F1 F2 V ∧ EqOn γ1 γ2 V := by
  obtain ⟨P, hP⟩ := actual_smooth_bounded_domain_frontier_nonempty D
  obtain ⟨W, hW, hPW, hWO, hConn, hScalar, hCoeff⟩ := hLocal P hP
  have hNonW : ∀ x∈W, gradient F2 x≠0 := by
    intro x hx
    exact hNonO x (hWO hx)
  obtain ⟨seed, hSeed, hC⟩ :=
    exists_actual_boundary_regular_component_and_source_cap
      D F2 hF2 (frontier (D.carrier : Set X)) W hW hConn hNonW
        P hP hP hPW
  refine ⟨P, W, seed, hP, hΓO hP, hW, hPW, hWO, hConn,
    hScalar, hCoeff, hSeed, ?_⟩
  dsimp only at hC ⊢
  obtain ⟨hCopen, hCconn, hSeedC, hCsub, hWC, hPC, hJoined,
    Kcap, V, hKsub, hVopen, hVne, hSeedV, hVK⟩ := hC
  refine ⟨hCopen, hCconn, hSeedC, hCsub, hWC, hPC, hJoined,
    Kcap, V, hKsub, hVopen, hVne, hSeedV, hVK, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx => hScalar (hKsub hx)
  · exact fun _ hx => hCoeff (hKsub hx)
  · exact fun _ hx => hScalar (hKsub (hVK hx))
  · exact fun _ hx => hCoeff (hKsub (hVK hx))

end WeightedCalderon.GreenSource
