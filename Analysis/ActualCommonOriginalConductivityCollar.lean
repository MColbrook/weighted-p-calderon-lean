module
public import ActualClosedDomainScalarGradientAgreement
public import LinearizedConductivityMetric
public import WeakProblem
/-! EVERY-frontier actual original scalar/weight agreement constructs ONE common
original coefficient collar. Actual C1 scalar equality gives actual gradient
equality through the relative closed-domain collar. The given genuine global
smooth SPD A1, already matching the first ORIGINAL DJ on the entire closure,
therefore matches the second ORIGINAL DJ on this collar. Its constructed
conductivity metric is globally smooth and has divergence coefficient A1, and
matches the two ORIGINAL nonlinear metrics on their stated closed sets.
Thus final global initialization may choose the SAME exterior coefficient and
geometry, after the separately proved boundary-local inverse result. No
whole-interior coefficient equality or second global comparison is asserted.
Codex AI; actual C1 gradient/closure uniqueness, original smooth weights,
Mathlib open unions/dense continuity and attributed conductivity-metric
algebra are reused. The local agreement premise is discharged by either the
whole-DN or local-full-C2-germ original initializer, never by a new axiom. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "X" => Space n

theorem exists_actual_common_original_conductivity_collar_of_local_agreement
    (D : SmoothBoundedDomain n) (hn : 3 ≤ n) (p : ℝ)
    (γ1 γ2 F1 F2 : X → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hF1 : ContDiff ℝ 1 F1) (hF2 : ContDiff ℝ 1 F2)
    (O : Set X) (A1 : CalderonN.MetricField n)
    (hA1 : CalderonN.SmoothMetric univ A1)
    (hMatch1 : EqOn A1 (linearizedConductivity p γ1 (gradient F1))
      (closure (D.carrier : Set X)))
    (hLocal : ∀ P∈frontier (D.carrier : Set X),∃ V : Set X,
      IsOpen V ∧ P∈V ∧ V⊆O ∧ IsConnected (V∩(D.carrier : Set X)) ∧
        EqOn F1 F2 (V∩(D.carrier : Set X)) ∧
        EqOn γ1 γ2 (V∩(D.carrier : Set X))) :
    CalderonN.SmoothMetric univ (conductivityMetricField A1) ∧
      (∀ x : X,∀ i j : Fin n,
        CalderonN.divergenceCoeff (conductivityMetricField A1) x i j=A1 x i j) ∧
      EqOn (conductivityMetricField A1) (linearizedMetric p γ1 (gradient F1))
        (closure (D.carrier : Set X)) ∧
      ∃ N : Set X,IsOpen N ∧ frontier (D.carrier : Set X)⊆N ∧ N⊆O ∧
        EqOn γ1 γ2 (closure (D.carrier : Set X)∩N) ∧
        EqOn F1 F2 (closure (D.carrier : Set X)∩N) ∧
        EqOn (gradient F1) (gradient F2) (closure (D.carrier : Set X)∩N) ∧
        EqOn A1 (linearizedConductivity p γ1 (gradient F1))
          (closure (D.carrier : Set X)∩N) ∧
        EqOn A1 (linearizedConductivity p γ2 (gradient F2))
          (closure (D.carrier : Set X)∩N) ∧
        EqOn (conductivityMetricField A1) (linearizedMetric p γ2 (gradient F2))
          (closure (D.carrier : Set X)∩N) := by
  classical
  let Γ := frontier (D.carrier : Set X)
  choose V hV hPV hVO _hConn hValues hWeights using
    (fun q : Γ => hLocal q q.2)
  let N : Set X := ⋃ q : Γ,V q
  have hN : IsOpen N := isOpen_iUnion hV
  have hΓN : Γ⊆N := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hPV ⟨x,hx⟩⟩
  have hNO : N⊆O := iUnion_subset hVO
  have hScalarOpen : EqOn F1 F2 ((D.carrier : Set X)∩N) := by
    intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx.2
    exact hValues q ⟨hxq,hx.1⟩
  have hWeightOpen : EqOn γ1 γ2 ((D.carrier : Set X)∩N) := by
    intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx.2
    exact hWeights q ⟨hxq,hx.1⟩
  have hClosure : closure (D.carrier : Set X)∩N⊆
      closure ((D.carrier : Set X)∩N) := by
    intro x hx
    simpa only [inter_comm] using hN.inter_closure ⟨hx.2,hx.1⟩
  have hScalarClosure := hScalarOpen.closure hF1.continuous hF2.continuous
  have hScalarClosed : EqOn F1 F2 (closure (D.carrier : Set X)∩N) :=
    fun x hx => hScalarClosure (hClosure hx)
  have hGradientClosed := actual_closed_domain_gradient_eq_of_local_C1_scalar_eq
    (D.carrier : Set X) N D.carrier.isOpen hN F1 F2 hF1 hF2 hScalarClosed
  obtain ⟨U1,hD1,hγU1⟩ := hγ1.1
  obtain ⟨U2,hD2,hγU2⟩ := hγ2.1
  have hWeightClosed : EqOn γ1 γ2 (closure (D.carrier : Set X)∩N) :=
    hWeightOpen.of_subset_closure
      ((hγU1.continuousOn.mono hD1).mono inter_subset_left)
      ((hγU2.continuousOn.mono hD2).mono inter_subset_left)
      (fun x hx => ⟨subset_closure hx.1,hx.2⟩) hClosure
  have hSecond : EqOn A1 (linearizedConductivity p γ2 (gradient F2))
      (closure (D.carrier : Set X)∩N) := by
    intro x hx
    refine (hMatch1 hx.1).trans ?_
    ext i j
    simp only [linearizedConductivity,LinearizedLocal.coefficient,
      hWeightClosed hx,hGradientClosed hx]
  have hMetric1 : EqOn (conductivityMetricField A1)
      (linearizedMetric p γ1 (gradient F1)) (closure (D.carrier : Set X)) := by
    intro x hx
    exact congrArg conductivityMetric (hMatch1 hx)
  have hMetric2 : EqOn (conductivityMetricField A1)
      (linearizedMetric p γ2 (gradient F2)) (closure (D.carrier : Set X)∩N) := by
    intro x hx
    exact congrArg conductivityMetric (hSecond hx)
  refine ⟨smoothMetric_conductivity A1 hA1.1 hA1.2,?_,hMetric1,N,hN,hΓN,hNO,
    hWeightClosed,hScalarClosed,hGradientClosed,(fun x hx => hMatch1 hx.1),hSecond,hMetric2⟩
  intro x i j
  exact divergenceCoeff_conductivity (by omega) A1 hA1.2 (mem_univ x) i j

end WeightedCalderon.CriticalRegularity
