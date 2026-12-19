module
public import production_contract_full.PhysicalChartQuantizationVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Common complete classical symbol of two actual boundary forms in a
genuine first-normal chart. The unity patch is nonvacuous and precedes
the full Schwartz operator association and every homogeneous coefficient. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.CommonClassicalBoundarySymbolAtPoint. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.compactSchwartzBoundaryLift._proof_1", "production_contract_full.PhysicalChartQuantizationVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
  let mut next : AuxLemmas := {}
  for (txt, providerTxt) in entries do
    let n := txt.toName
    let provider := providerTxt.toName
    let env ← getEnv
    let ci ← getConstInfo n
    unless ci.name == n do
      throwError "Canonical seed name mismatch"
    match env.getModuleIdxFor? n with
    | some idx =>
      unless env.header.moduleNames[idx.toNat]! == provider do
        throwError "Canonical seed provider mismatch: {n}"
    | none =>
      unless (← getMainModule) == provider do
        throwError "Canonical seed is not from its reviewed provider: {n}"
    match ci with
    | .thmInfo _ => pure ()
    | .defnInfo v =>
      unless v.safety == .safe do
        throwError "Canonical seed definition is not safe: {n}"
    | .axiomInfo _ =>
      unless env.isImportedConst n do
        throwError "Local declaration projection rejected: {n}"
    | _ => throwError "Unsupported canonical seed kind: {n}"
    unless (← isProp ci.type) do
      throwError "Canonical seed is not a proposition: {n}"
    if ci.isUnsafe || ci.type.hasFVar || ci.type.hasMVar then
      throwError "Unpermitted or open canonical seed: {n}"
    let axs ← Lean.collectAxioms n
    if axs.contains n then
      throwError "Unproved canonical dependency: {n}"
    for ax in axs do
      unless permitted.contains ax do
        throwError "Canonical dependency outside permitted set: {n}, {ax}"
    let key : AuxLemmaKey := { type := ci.type, isPrivate := false, defeq := false }
    if let some prior := next.lemmas.find? key then
      unless prior == (n, ci.levelParams) do
        throwError "Conflicting exact canonical cache key: {n}"
    else
      next := { next with lemmas := next.lemmas.insert key (n, ci.levelParams) }
  modifyEnv fun env => auxLemmasExt.modifyState env fun _ => next

def CommonClassicalBoundarySymbolAtPoint {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (P : Space (m+1)) (O : Set (Space (m+1))) : Prop :=
  ∃ (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (q : Space (m+1)) (A : SmoothBoundaryAtlas D) (i : Fin A.N),
    ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
    Bornology.IsBounded E.source ∧
    (∀ z∈E.source,E z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) ∧
    q∈E.source ∧ E q=P ∧ P∈E.target ∧ E.target⊆O ∧ q 0=0 ∧
    (A.chart i).source=E.target ∧
    (∀ y,boundaryChartParametrization D A i y=E (firstNormalEmbedding (y,0))) ∧
    boundaryChartParameterDomain D A i={y | firstNormalEmbedding (y,0)∈E.source} ∧
    ∀ (Y : Set (Space m)),IsCompact Y →
      Y⊆{y | firstNormalEmbedding (y,0)∈E.source} →
      ∃ (sigma : Space m → ℝ) (V : Set (Space m))
        (eta : ContDiffBump (0 : ℝ))
        (s sbar : Space m → Space m → ℂ) (r : Space m × Space m → ℂ),
        ContDiff ℝ ∞ sigma ∧ HasCompactSupport sigma ∧
        tsupport sigma⊆{y | firstNormalEmbedding (y,0)∈E.source} ∧
        IsOpen V ∧ Y⊆V ∧ V⊆{y | firstNormalEmbedding (y,0)∈E.source} ∧
        (∀ y∈V,sigma y=1) ∧
        tsupport (fun y => (sigma y : ℂ)) ×ˢ Icc (-eta.rOut) eta.rOut ⊆
          firstNormalEmbedding ⁻¹' E.source ∧
        IsSmoothingSymbol r ∧
        (∀ y nu,s y nu=sbar y nu+r (y,(2*Real.pi)⁻¹ • nu)) ∧
        FormLocalChartQuantization D B E (fun y => (sigma y : ℂ)) eta A i sigma s ∧
        FormLocalChartQuantization D Bbar E (fun y => (sigma y : ℂ)) eta A i sigma sbar ∧
        (∀ Z : Set (Space m),IsCompact Z →
          Z⊆{y | firstNormalEmbedding (y,0)∈E.source} →
          ∃ (H : CompactClassicalSymbol
              {y | firstNormalEmbedding (y,0)∈E.source} Z 1 s)
            (Hbar : CompactClassicalSymbol
              {y | firstNormalEmbedding (y,0)∈E.source} Z 1 sbar),
            H.coefficient=Hbar.coefficient) ∧
        ∀ f : 𝓢(Space m,ℂ),
          ContDiffOn ℝ ∞ (symbolQuantization s f)
            {y | firstNormalEmbedding (y,0)∈E.source} ∧
          ContDiffOn ℝ ∞ (symbolQuantization sbar f)
            {y | firstNormalEmbedding (y,0)∈E.source} ∧
          ∀ y∈{y | firstNormalEmbedding (y,0)∈E.source},
            Integrable (fun xi : Space m =>
              Complex.exp (Complex.I*(⟪xi,(2*Real.pi) • y⟫_ℝ : ℂ))*
                s y ((2*Real.pi) • xi)*(𝓕 f) xi) ∧
            Integrable (fun xi : Space m =>
              Complex.exp (Complex.I*(⟪xi,(2*Real.pi) • y⟫_ℝ : ℂ))*
                sbar y ((2*Real.pi) • xi)*(𝓕 f) xi)

end PalomarPaper
end
