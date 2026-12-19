module
public import production_contract_full.CommonClassicalBoundarySymbolStatements
public import FullPaperChartQuantizationCongruence
/-! The SAME two complete symbols and the SAME atlas survive full rough
boundary-form identification. No values outside the H1/2 carrier are used. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal SchwartzMap
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem commonClassicalBoundarySymbolAtPoint_congr_on_H12 {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (B Bbar C Cbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hB : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → B f g=C f g)
    (hBbar : ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → Bbar f g=Cbar f g)
    (P : Space (m+1)) (O : Set (Space (m+1)))
    (hCommon : CommonClassicalBoundarySymbolAtPoint D B Bbar P O) :
    CommonClassicalBoundarySymbolAtPoint D C Cbar P O := by
  obtain ⟨E,q,A,i,hE,hEi,hBs,hSide,hq,hEq,hPT,hEO,hq0,hSource,hParam,hDomain,hFamily⟩ :=
    hCommon
  refine ⟨E,q,A,i,hE,hEi,hBs,hSide,hq,hEq,hPT,hEO,hq0,hSource,hParam,hDomain,?_⟩
  intro Y hY hYF
  obtain ⟨sigma,V,eta,s,sbar,r,hsigma,hSigmaC,hSupp,hV,hYV,hVF,hOne,hTube,
    hr,hFormula,hQuant,hQuantbar,hPair,hSchwartz⟩ := hFamily Y hY hYF
  have hSigmaComplex : HasCompactSupport (fun y => (sigma y : ℂ)) :=
by
    simpa only [Function.comp_def] using!
      hSigmaC.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have hQuant' := formLocalChartQuantization_congr_on_H12 D B C hB E hEi
    (fun y => (sigma y : ℂ)) (Complex.ofRealCLM.contDiff.comp hsigma)
    hSigmaComplex eta hTube A i sigma s hQuant
  have hQuantbar' := formLocalChartQuantization_congr_on_H12 D Bbar Cbar hBbar E hEi
    (fun y => (sigma y : ℂ)) (Complex.ofRealCLM.contDiff.comp hsigma)
    hSigmaComplex eta hTube A i sigma sbar hQuantbar
  exact ⟨sigma,V,eta,s,sbar,r,hsigma,hSigmaC,hSupp,hV,hYV,hVF,hOne,hTube,
    hr,hFormula,hQuant',hQuantbar',hPair,hSchwartz⟩

end PalomarPaper
end
