module
public import SmoothClosedC1AlphaCoefficient
public import CompactFirstJetFiniteNoncriticalBackgrounds

/-! The FIRST assertion of manuscript Corollary6.3, with its LITERAL coefficient
topology: nonempty smooth positive weights compact in the actual closed
C1,alpha sum norm. Exact value/gradient projection continuity is PROVED.
Common original scalar/actual-gradient Holder bounds, actual weak Dirichlet
solutions and finitely many FIXED smooth real boundary data are CONSTRUCTED.
The positive margin holds on the ENTIRE closure and the SAME scalar/gradient
identifies EVERY weak solution. Source n>=3,p>1,p!=2,alpha in(0,1) are retained.
No compactness of higher derivatives, ambient extension selection, solution
equicontinuity, background family or noncriticality certificate is supplied.
The 'moreover' nonlinear-DN C2alpha-germ inverse clause remains separate.
Codex AI; attributed first-log uniform PDE/uncapping,
actual C1alpha norm projections, noncritical datum and compact cover reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_finite_noncritical_backgrounds_for_C1alpha_compact_smooth_weights
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 3≤n)
    (p : ℝ) (hp : 1<p) (hp2 : p≠2) (α : ℝ≥0) (hα : 0<α) (hα1 : α<1)
    (K : Set (SmoothClosedC1AlphaWeight D α)) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ (N : ℕ) (f : Fin N → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)))
      (c : ℝ) (U : K → Fin N → Space n → ℝ),
      1≤N ∧ 0<c ∧
      (∀ x i,ContDiff ℝ 1 (U x i) ∧
        IsWeakSolution D.carrier p (smoothClosedC1AlphaWeightRepresentative x.val)
          (U x i) (gradient (U x i)) ∧
        SameTrace D.carrier p (U x i) ((f i) : Space n → ℝ)
          (gradient (U x i)) (gradient ((f i) : Space n → ℝ)) ∧
        EqOn (U x i) ((f i) : Space n → ℝ) (frontier (D.carrier : Set (Space n))) ∧
        ∀ (u : Space n → ℝ) (g : Space n → Space n),
          IsWeakSolution D.carrier p (smoothClosedC1AlphaWeightRepresentative x.val) u g →
          SameTrace D.carrier p u ((f i) : Space n → ℝ) g (gradient ((f i) : Space n → ℝ)) →
          U x i=ᵐ[domainMeasure D.carrier]u ∧
          gradient (U x i)=ᵐ[domainMeasure D.carrier]g) ∧
      ∀ x,∃ i : Fin N,∀ y∈closure (D.carrier : Set (Space n)),
        c≤‖gradient (U x i) y‖ ∧ gradient (U x i) y≠0 := by
  exact exists_actual_finite_noncritical_backgrounds_on_compact_coefficient_first_jets
    D (by omega) p hp K hK smoothClosedC1AlphaWeightRepresentative
    (fun w => (smoothClosedC1AlphaWeightRepresentative_spec w).1)
    (smoothClosedC1AlphaWeight_value_projection_continuous D α)
    (fun w => w.1.1.2)
    (smoothClosedC1AlphaWeight_gradient_projection_continuous D α)
    (fun w y => (smoothClosedC1AlphaWeightRepresentative_spec w).2.2 y)

end WeightedCalderon.CriticalRegularity
