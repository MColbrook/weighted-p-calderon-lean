module
public import ActualSingularOriginalGreenInitialization
public import ActualOriginalBareGreenContactCompletion
/-! Actual original DATA and boundary-local agreement complete the
singular ORIGINAL pair on the entire closed domain. All exterior
geometry, coupled Green kernels, true component/contact and smooth potentials
are constructed by the attributed source and continuation ancestors.
Codex AI; natural geometry composer adapted from Codex AI;
SAME-Q singular contact by Codex AI and actual
component/contact and bare-Green continuation proofs retain attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.PhysicalExterior WeightedCalderon.SingularSource
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m + 1) := ⟨by omega⟩
local notation "X" => Space (m + 1)

theorem actual_singular_original_DATA_local_agreement_implies_closed_agreement
    (D : SmoothBoundedDomain (m + 1)) (hn : 3 ≤ m + 1) (hp : 1 < p) (hp2 : p < 2)
    (γ1 γ2 F1 F2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hF1 : ContDiff ℝ ∞ F1) (hF2 : ContDiff ℝ 1 F2)
    (ha1 : ContinuousOn (gradient F1) (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn (gradient F2) (closure (D.carrier : Set X)))
    (hweak1 : IsWeakSolution D.carrier p γ1 F1 (gradient F1))
    (hweak2 : IsWeakSolution D.carrier p γ2 F2 (gradient F2))
    (hRelative2 : ContDiffOn ℝ ∞ F2
      (closure (D.carrier : Set X) ∩ {x | gradient F2 x ≠ 0}))
    (hNon1 : ∀ x ∈ closure (D.carrier : Set X), gradient F1 x ≠ 0)
    (Oc : Set X) (hOc : IsOpen Oc)
    (hΓOc : frontier (D.carrier : Set X) ⊆ Oc)
    (hNon2Oc : ∀ x ∈ Oc, gradient F2 x ≠ 0)
    (A1 : MetricField (m + 1)) (hA1 : SmoothMetric univ A1)
    (hAM1 : EqOn A1 (linearizedConductivity p γ1 (gradient F1))
      (closure (D.carrier : Set X)))
    (hData : actualSingularDataForm D hp hp2 γ1 (gradient F1) hγ1 ha1
        (fun x hx => hNon1 x (frontier_subset_closure hx)) =
      actualSingularDataForm D hp hp2 γ2 (gradient F2) hγ2 ha2
        (fun x hx => hNon2Oc x (hΓOc hx)))
    (hLocal : ∀ P ∈ frontier (D.carrier : Set X), ∃ V : Set X,
      IsOpen V ∧ P ∈ V ∧ V ⊆ Oc ∧ IsConnected (V ∩ (D.carrier : Set X)) ∧
      EqOn F1 F2 (V ∩ (D.carrier : Set X)) ∧
      EqOn γ1 γ2 (V ∩ (D.carrier : Set X))) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) ∧
      EqOn F1 F2 (closure (D.carrier : Set X)) ∧
      EqOn (gradient F1) (gradient F2) (closure (D.carrier : Set X)) ∧
      (∀ x ∈ closure (D.carrier : Set X), gradient F2 x ≠ 0) := by
  classical
  have hF1C1 : ContDiff ℝ 1 F1 := hF1.of_le (by simp)
  obtain ⟨Dhat, O, N, P, seed, G1, G2, _hClosure, _hExterior,
    _hOOc, hN, _hΓN, _hNOc, _hP, hSeed, hNonSeed, hPN, hPE,
    hPC, hgN, hG1N, hG2N, hG1C, hG2C, hExteriorGreen,
    hWeightN, hScalarN⟩ :=
      exists_actual_singular_original_green_initialization
        D hn hp hp2 γ1 γ2 F1 F2 hγ1 hγ2 hF1C1 hF2 ha1 ha2
          hweak1 hF1.contDiffOn hweak2
          hRelative2 hNon1 Oc hOc hΓOc hNon2Oc A1 hA1 hAM1 hData hLocal
  have hClosed := actual_original_bare_green_contact_completes_closed_domain
    D F1 F2 seed hn (by linarith) γ1 γ2 hγ1 hγ2 hF1C1 hF2
      hF1.contDiffOn hweak1 hweak2 hRelative2 hNon1 hSeed hNonSeed
      N (O : Set X) hN O.isOpen P hPN hPC hPE
      (conductivityMetricField A1) hgN G1 G2 hG1N hG2N hG1C hG2C
      hWeightN hScalarN hExteriorGreen
  exact ⟨hClosed.1, hClosed.2.1, hClosed.2.2.1, hClosed.2.2.2.1⟩

end WeightedCalderon.CriticalRegularity
