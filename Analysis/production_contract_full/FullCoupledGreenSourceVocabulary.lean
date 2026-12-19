module
public import production_contract_full.CanonicalCoupledGreenSourceVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.LocalGreenScalingVocabulary
public import production_contract_full.LocalGreenSingularityStatements
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import production_contract_full.SecondVariationStatements
/-! Canonical physical meaning of the interior weighted coordinate in the
same enlarged full-pair source and all compact Green potentials. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000

/- Canonical auxiliary proof cache for PalomarPaper.HasFullCoupledCompactGreenSources. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_1", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_2", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_3", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_4", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.IsCanonicalCoupledH1Reading._proof_1", "production_contract_full.CanonicalCoupledGreenSourceVocabulary"), ("PalomarPaper.IsCoupledExteriorHilbertSource._proof_1", "production_contract_full.CoupledExteriorHilbertVocabulary"), ("PalomarPaper.IsCoupledExteriorHilbertSource._proof_2", "production_contract_full.CoupledExteriorHilbertVocabulary"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_1", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_2", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary"), ("PalomarPaper.dilatedProductDistribution._proof_1", "production_contract_full.LocalGreenScalingVocabulary"), ("PalomarPaper.fluxDerivative._proof_6", "production_contract_full.MatrixKernelVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def HasFullCoupledCompactGreenSources {m : ℕ}
    (D Dhat : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1))) (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (d : CoupledExteriorData D p γ a B Ω S g)
    (T : Set (Space (m+1))) (gJ : MatrixField (m+1))
    (H : Space (m+1)×Space (m+1)→ℝ) : Prop :=
  ∀ K : Set (Space (m+1)),IsCompact K → K⊆T →
    ∃ V : Opens (Space (m+1)),K∪frontier (D.carrier : Set (Space (m+1)))⊆V ∧
      (V : Set (Space (m+1)))⊆T ∧
      ∃ (R : (d.exteriorSpace.toSubmodule×weightedGradientSpace D.carrier p γ a)→L[ℝ]
          HkAmbient (m+1) 1 (univ : Set (Space (m+1))))
        (hR : ∀ u,IsHkJet (R u)),
        IsCanonicalCoupledH1Reading D p γ a B Ω S g d V R hR ∧
        (∀ F : Lp ℝ 2 (domainMeasure Dhat.carrier),
          (∀ᵐ x ∂domainMeasure Dhat.carrier,x∉K → F x=0) →
          ∃ ell : StrongDual ℝ
              (d.exteriorSpace.toSubmodule×weightedGradientSpace D.carrier p γ a),
            (∀ test,Integrable (fun x => F x*hkBase ⟨R test,hR test⟩ x)
              (domainMeasure Dhat.carrier) ∧
              ell test=∫ x,F x*hkBase ⟨R test,hR test⟩ x ∂domainMeasure Dhat.carrier ∧
              d.form (d.fullSource ell) test=
                ∫ x,F x*hkBase ⟨R test,hR test⟩ x ∂domainMeasure Dhat.carrier) ∧
            ∀ φ : SmoothTest V,
              Integrable (matrixPairDensity (metricConductivity gJ)
                (h1Gradient ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩)
                (gradient φ.toFun)) (domainMeasure V) ∧
              Integrable (fun x => F x*φ x) (domainMeasure V) ∧
              (∫ x,matrixPairDensity (metricConductivity gJ)
                (h1Gradient ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩)
                (gradient φ.toFun) x ∂domainMeasure V)=
                  ∫ x,F x*φ x ∂domainMeasure V) ∧
        ∀ f : SmoothTest Dhat.carrier,tsupport f.toFun⊆V →
          ∃ (ell : StrongDual ℝ
              (d.exteriorSpace.toSubmodule×weightedGradientSpace D.carrier p γ a))
            (v : Space (m+1)→ℝ),
            (∀ test,Integrable (fun x => f x*hkBase ⟨R test,hR test⟩ x)
              (domainMeasure Dhat.carrier) ∧
              ell test=∫ x,f x*hkBase ⟨R test,hR test⟩ x ∂domainMeasure Dhat.carrier) ∧
            ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
            v=ᵐ[domainMeasure V] hkBase ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩ ∧
            ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure Dhat.carrier) ∧
              (∫ y,H (x,y)*f y ∂domainMeasure Dhat.carrier)=v x
end PalomarPaper
end
