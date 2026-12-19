module
public import FirstLogOriginalClosedDomainScalarExtension
public import DomainFirstLogUniformExtension

/-! Source-only uncapped scalar C1/Holder regularity, UNIFORM over every smooth
positive coefficient with genuine value and first-gradient bounds ONLY on the
actual domain. The compact logs are individual constructions; their first-log
budgets, common exponent, scalar/actual-Df bounds precede EVERY coefficient.
The actual EVERY-solution identity retains the full original all-W01p law and
original-p trace. No higher/outside coefficient budget or equicontinuity input.
Codex AI; attributed first-log source/limit and
actual compact-log/order/weak congruence proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_original_weight_closed_domain_scalar_C1_holder_extension
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2≤n)
    (p : ℝ) (hp : 1<p) (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (c C N : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0≤N) :
    ∃ a A B M : ℝ≥0,0<a ∧ a<1 ∧
      ∀ (γ : Space n → ℝ),SmoothPositiveWeight D.carrier γ →
      (∀ x∈D.carrier,c≤γ x ∧ γ x≤C ∧ ‖gradient γ x‖≤N) →
      ∃ F : Space n → ℝ,
        ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ HolderWith A a (fderiv ℝ F) ∧
        (∀ x,‖fderiv ℝ F x‖≤B) ∧
        (∀ x∈closure (D.carrier : Set (Space n)),‖F x‖≤M) ∧
        EqOn F f0 (frontier (D.carrier : Set (Space n))) ∧
        ∀ (u : Space n → ℝ) (g : Space n → Space n),
          IsWeakSolution D.carrier p γ u g →
          SameTrace D.carrier p u f0 g (gradient f0) →
          F=ᵐ[domainMeasure D.carrier]u ∧
          gradient F=ᵐ[domainMeasure D.carrier]g := by
  obtain ⟨J0,J1,hJ0,hJ1,hLogs⟩ :=
    exists_actual_domain_first_log_extension_with_uniform_budgets D c C N hc hC hN
  obtain ⟨a,A,B,M,ha,ha1,hFamily⟩ :=
    exists_first_log_uniform_original_closed_domain_scalar_C1_holder_extension
      D hn p hp f0 hf0 J0 J1 hJ0 hJ1
  refine ⟨a,A,B,M,ha,ha1,?_⟩
  intro γ hγ hBand
  obtain ⟨b,V,hb,hbc,hV,hcl,hMatch,hb0,hb1⟩ := hLogs γ hγ hBand
  obtain ⟨F,hF,hFc,hFH,hFB,hFM,hF0,hAny⟩ := hFamily b hb hbc hb0 hb1
  have hWeight : (fun x => Real.exp (b x))=ᵐ[domainMeasure D.carrier]γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hMatch x (hcl (subset_closure hx))
  refine ⟨F,hF,hFc,hFH,hFB,hFM,hF0,?_⟩
  intro u g hu ht
  exact hAny u g
    (actual_weak_solution_weight_congr_ae D.carrier p γ
      (fun x => Real.exp (b x)) u g hWeight.symm hu) ht

end WeightedCalderon.CriticalRegularity
