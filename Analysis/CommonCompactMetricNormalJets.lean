module
public import CommonCompactMetricExtension
public import PureNormalBoundaryJets
import Mathlib.Tactic
/-! A common ambient smooth positive metric patch from PURE NORMAL one-sided
jets. The attributed pinned Taylor symmetry argument constructs every mixed
within jet, then the actual common compact metric extension constructs ONE
ambient pair and ONE open positive tube. No mixed-jet/extension/width input.
Physical boundary atlas/globalization remains separate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter Matrix CalderonN Metric
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_common_metric_extensions_from_normal_jets
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (K O : Set P) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (A₁ A₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ (lowerHalfSpace P))
    (hA₂ : ContDiffOn ℝ ∞ A₂ (lowerHalfSpace P))
    (hSym₁ : ∀ q ∈ lowerHalfSpace P,(A₁ q).IsSymm)
    (hSym₂ : ∀ q ∈ lowerHalfSpace P,(A₂ q).IsSymm)
    (hPos₁ : ∀ p ∈ K,(A₁ (p,0)).PosDef)
    (hPos₂ : ∀ p ∈ K,(A₂ (p,0)).PosDef)
    (hNormal : ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k A₁ (lowerHalfSpace P) (p,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k A₂ (lowerHalfSpace P) (p,0) (fun _ => (0,1))) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧
      ∃ B₁ B₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ ∞ B₁ ∧ ContDiff ℝ ∞ B₂ ∧
      (∀ q,(B₁ q).IsSymm) ∧ (∀ q,(B₂ q).IsSymm) ∧
      EqOn B₁ A₁ (W ×ˢ Iic 0) ∧ EqOn B₂ A₂ (W ×ˢ Iic 0) ∧
      EqOn B₁ B₂ (upperJetHalfSpace P) ∧
      ∃ r > 0,∀ p ∈ W,∀ t ∈ closedBall (0 : ℝ) r,
        (B₁ (p,t)).PosDef ∧ (B₂ (p,t)).PosDef := by
  exact exists_common_ambient_smooth_metric_extensions K O hK hO hKO A₁ A₂ hA₁ hA₂
    hSym₁ hSym₂ hPos₁ hPos₂
    (iteratedFDerivWithin_eq_of_normal_jets_eq_on O hO A₁ A₂ hA₁ hA₂ hNormal)

end WeightedCalderon.InterfaceGluing
