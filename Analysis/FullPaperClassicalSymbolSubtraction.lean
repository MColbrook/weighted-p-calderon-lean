module
public import FullPaperClassicalSymbolSourceBridge
public import ClassicalSymbolSmoothingPerturbation
/-! The full coefficient sequence survives subtraction of the SAME actual
scaled smoothing correction. These are auxiliary conversion lemmas, not
assumptions of the final boundary-symbol theorem. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set CalderonPaper
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isSmoothingSymbol_neg {m : ℕ} (a : Space m × Space m → ℂ)
    (ha : IsSmoothingSymbol a) : IsSmoothingSymbol (fun q => -a q) := by
  refine ⟨ha.1.neg,?_⟩
  intro alpha beta N
  obtain ⟨C,hC,hBound⟩ := ha.2 alpha beta N
  refine ⟨C,hC,?_⟩
  intro x xi
  have hInner : (fun zeta => iteratedFDeriv ℝ alpha (fun v => -a (v,zeta)) x) =
      -(fun zeta => iteratedFDeriv ℝ alpha (fun v => a (v,zeta)) x) := by
    funext zeta
    exact iteratedFDeriv_neg_apply
  rw [hInner,iteratedFDeriv_neg_apply,norm_neg]
  exact hBound x xi

theorem native_classical_symbol_congr {m : ℕ}
    {U K : Set (Space m)} {order : ℤ}
    {s t : Space m → Space m → ℂ} (h : s=t)
    (H : CompactClassicalAngularSymbol U K order s) :
    ∃ H' : CompactClassicalAngularSymbol U K order t,
      H'.coefficient=H.coefficient := by
  subst t
  exact ⟨H,rfl⟩

theorem compactClassicalSymbol_sub_scaled_smoothing {m : ℕ}
    {U K : Set (Space m)} (hU : IsOpen U) (hKU : K⊆U)
    (sbar : Space m → Space m → ℂ) (a : Space m × Space m → ℂ)
    (ha : IsSmoothingSymbol a) (c : ℝ) (hc : c≠0)
    (H : CompactClassicalSymbol U K 1 (fun x xi => sbar x xi+a (x,c • xi))) :
    ∃ Hbar : CompactClassicalSymbol U K 1 sbar,
      Hbar.coefficient=H.coefficient := by
  obtain ⟨Hn,hCoeff⟩ :=
    WeightedCalderon.OscillatoryKernel.classical_symbol_add_scaled_smoothing
      hU hKU (toNativeCompactClassicalSymbol H) (fun q => -a q)
      (isSmoothingSymbol_neg a ha) c hc
  have hFun : (fun x xi => (sbar x xi+a (x,c • xi))+-a (x,c • xi))=sbar := by
    funext x xi
    ring
  obtain ⟨Hn',hCoeff'⟩ := native_classical_symbol_congr hFun Hn
  exact ⟨ofNativeCompactClassicalSymbol Hn',hCoeff'.trans hCoeff⟩

end PalomarPaper
end
