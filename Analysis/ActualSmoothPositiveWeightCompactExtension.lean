module
public import GeometricBoundary
public import CompactSmoothScalarGermAssembly
/-! Actual compact smooth representative of an original smooth positive
weight near the entire closed domain. The neighborhood witness is
eliminated before any Banach jet structures are imported. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_smooth_positive_weight_compact_extension
    {n : ℕ} (D : SmoothBoundedDomain n)
    (gamma : Space n → ℝ) (hgamma : SmoothPositiveWeight D.carrier gamma) :
    ∃ V : Set (Space n), IsOpen V ∧ closure (D.carrier : Set (Space n))⊆V ∧
      ∃ Gamma : Space n → ℝ,
        ContDiff ℝ ∞ Gamma ∧ HasCompactSupport Gamma ∧ EqOn Gamma gamma V := by
  obtain ⟨W,hKW,hgammaW⟩ := hgamma.1
  obtain ⟨V,hV,hKV,hVW,Gamma,hGamma,hGammac,hGammaSupp,hGammaEq⟩ :=
    WeightedCalderon.InterfaceGluing.exists_compact_smooth_scalar_extension_of_local_germs
      (closure (D.carrier : Set (Space n))) (W : Set (Space n)) univ
      D.bounded.isCompact_closure W.isOpen hKW gamma
      (fun x hx => ⟨(W : Set (Space n)),W.isOpen,hKW hx,gamma,hgammaW,fun _ _ => rfl⟩)
  exact ⟨V,hV,hKV,Gamma,hGamma,hGammac,fun x hx => hGammaEq ⟨mem_univ x,hx⟩⟩

end WeightedCalderon.WeakProblem
end
