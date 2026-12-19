module
public import production_contract_full.SobolevVocabulary
public import FullPaperWeakDNSourceBridge
public import NoncriticalDirichlet
/-! Full Theorem 1.2 in the concrete Mathlib-only statement vocabulary.
All dimensions n>=2 and p>1, including p=2 and p=n.
Existing actual construction/weak Dirichlet proofs and attributed PDEAtlas/OpenAI
Calderon arguments are reused. New source identifications: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open MeasureTheory Set
open scoped ENNReal ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem noncritical_solution
    (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (O : Set (Space n)) (hO : IsOpen O) (K : Set (Space n))
    (hK : IsCompact K) (hKO : K ⊆ O) (γ : Space n → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x) :
    ∃ (W : TopologicalSpace.Opens (Space n)) (u : Space n → ℝ),
      K ⊆ (W : Set (Space n)) ∧ IsCompact (closure (W : Set (Space n))) ∧
      closure (W : Set (Space n)) ⊆ O ∧ ContDiffOn ℝ ∞ u (W : Set (Space n)) ∧
      (∀ x ∈ W, 0 < ‖_root_.gradient u x‖) ∧
      (∀ x ∈ W, (∑ i : Fin n, coordinatePartial i
        (fun y => γ y * ‖_root_.gradient u y‖ ^ (p - 2) * _root_.gradient u y i) x) = 0) ∧
      ∀ φ : SmoothTest W,
        (∫ x : Space n, ⟪((γ x * ‖_root_.gradient u x‖ ^ (p - 2)) • _root_.gradient u x),
          _root_.gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := by
  simpa only [coordinatePartial,PDE.partialDeriv,WeightedCalderon.flux] using!
    WeightedCalderon.Nonlinear.exists_smooth_noncritical_solution_in_dimension
      n hn p hp O hO K hK hKO γ hγ hγpos

theorem smooth_noncritical_Dirichlet_datum
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ) :
    ∃ (f u : Space n → ℝ) (W : TopologicalSpace.Opens (Space n)),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      MemW1p D.carrier p f (_root_.gradient f) ∧
      IsWeakSolution D.carrier p γ u (_root_.gradient u) ∧
      SameTrace D.carrier p u f (_root_.gradient u) (_root_.gradient f) ∧
      (∀ x ∈ closure (D.carrier : Set (Space n)), f x = u x) ∧
      closure (D.carrier : Set (Space n)) ⊆ (W : Set (Space n)) ∧
      ContDiffOn ℝ ∞ u (W : Set (Space n)) ∧
      (∀ x ∈ W, 0 < ‖_root_.gradient u x‖) ∧
      (∀ x ∈ W, (∑ i : Fin n, coordinatePartial i
        (fun y => γ y * ‖_root_.gradient u y‖ ^ (p - 2) * _root_.gradient u y i) x) = 0) ∧
      ∀ (v : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ v g → SameTrace D.carrier p v f g (_root_.gradient f) →
        u =ᵐ[domainMeasure D.carrier] v ∧ _root_.gradient u =ᵐ[domainMeasure D.carrier] g := by
  obtain ⟨f,u,W,hf,hfc,hfm,hu,ht,hfu,hDW,huS,hne,hEq,hUnique⟩ :=
    WeightedCalderon.Nonlinear.exists_smooth_noncritical_Dirichlet_datum
      (toSourceDomain D) hn p hp γ hγ
  refine ⟨f,u,W,hf,hfc,
    (memW1p_iff_source D.carrier p f (_root_.gradient f)).mpr hfm,
    (weakSolution_iff_source D.carrier p γ u (_root_.gradient u)).mpr hu,
    ht,hfu,hDW,huS,hne,?_,?_⟩
  · simpa only [coordinatePartial,PDE.partialDeriv] using hEq
  · intro v g hv htrace
    exact hUnique v g ((weakSolution_iff_source D.carrier p γ v g).mp hv) htrace

end PalomarPaper
