module
public import ActualSuperquadraticOriginalDataGlobalAgreement
public import ActualSingularOriginalDataGlobalAgreement
public import ActualOriginalBareGreenContactCompletion
/-! BOTH strict-p original DATA branches complete the SAME original pair.
The respective actual source/Green factories construct all geometry and
kernels; bare-Green continuation derives every smooth potential and fills
the genuine second regular component. No geometry, Green, potential or
whole-component agreement is a caller certificate. Codex AI.
Attributed original source, regularity, common-contact and continuation
proofs retain their authorship. No exclusion p=n is introduced. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory TopologicalSpace CalderonN
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.PhysicalExterior WeightedCalderon.SuperquadraticSource
open WeightedCalderon.SingularSource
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

theorem actual_original_DATA_local_agreement_implies_closed_agreement
    (D : SmoothBoundedDomain (m + 1)) (hn : 3 ≤ m + 1) (hp : 1 < p) (hpne : p ≠ 2)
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
    (hDataSuper : ∀ hpp : 2 < p,
      actualSuperquadraticDataForm D hpp γ1 (gradient F1) hγ1 ha1 =
        actualSuperquadraticDataForm D hpp γ2 (gradient F2) hγ2 ha2)
    (hDataSing : ∀ hpp : p < 2,
      actualSingularDataForm D hp hpp γ1 (gradient F1) hγ1 ha1
          (fun x hx => hNon1 x (frontier_subset_closure hx)) =
        actualSingularDataForm D hp hpp γ2 (gradient F2) hγ2 ha2
          (fun x hx => hNon2Oc x (hΓOc hx)))
    (hLocal : ∀ P ∈ frontier (D.carrier : Set X), ∃ V : Set X,
      IsOpen V ∧ P ∈ V ∧ V ⊆ Oc ∧ IsConnected (V ∩ (D.carrier : Set X)) ∧
      EqOn F1 F2 (V ∩ (D.carrier : Set X)) ∧
      EqOn γ1 γ2 (V ∩ (D.carrier : Set X))) :
    EqOn γ1 γ2 (closure (D.carrier : Set X)) ∧
      EqOn F1 F2 (closure (D.carrier : Set X)) ∧
      EqOn (gradient F1) (gradient F2) (closure (D.carrier : Set X)) ∧
      (∀ x ∈ closure (D.carrier : Set X), gradient F2 x ≠ 0) := by
  rcases lt_or_gt_of_ne hpne with hpp | hpp
  · exact actual_singular_original_DATA_local_agreement_implies_closed_agreement
      D hn hp hpp γ1 γ2 F1 F2 hγ1 hγ2 hF1 hF2 ha1 ha2 hweak1 hweak2
        hRelative2 hNon1 Oc hOc hΓOc hNon2Oc A1 hA1 hAM1
        (hDataSing hpp) hLocal
  · exact actual_superquadratic_original_DATA_local_agreement_implies_closed_agreement
      D hn hpp γ1 γ2 F1 F2 hγ1 hγ2 hF1 hF2 ha1 ha2 hweak1 hweak2
        hRelative2 hNon1 Oc hOc hΓOc hNon2Oc A1 hA1 hAM1
        (hDataSuper hpp) hLocal

end WeightedCalderon.CriticalRegularity
