module
public import production_contract_full.CoupledGreenSourceVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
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

/- Canonical auxiliary proof cache for PalomarPaper.IsCanonicalCoupledH1Reading. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_1", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_2", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_3", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_4", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.IsCoupledExteriorHilbertSource._proof_1", "production_contract_full.CoupledExteriorHilbertVocabulary"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_1", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_2", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsCanonicalCoupledH1Reading {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1))) (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (d : CoupledExteriorData D p γ a B Ω S g) (V : Opens (Space (m+1)))
    (R : (d.exteriorSpace.toSubmodule×weightedGradientSpace D.carrier p γ a)→L[ℝ]
      HkAmbient (m+1) 1 (univ : Set (Space (m+1))))
    (hR : ∀ u,IsHkJet (R u)) : Prop :=
  (∀ u,hkBase ⟨R u,hR u⟩=ᵐ[domainMeasure Ω]
    hkBase (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel u.1)) ∧
  (∀ u,h1Gradient ⟨R u,hR u⟩=ᵐ[domainMeasure Ω]
    h1Gradient (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel u.1)) ∧
  ∀ u,(fun x => linearizedSqrtAction p (γ x) (a x) (h1Gradient ⟨R u,hR u⟩ x))
    =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
    fun x => d.lift (d.innerTrace
      (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel u.1)) x+u.2.val x

def HasCanonicalCoupledCompactGreenPotentials {m : ℕ}
    (D Dhat : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1))) (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (d : CoupledExteriorData D p γ a B Ω S g)
    (T : Set (Space (m+1))) (H : Space (m+1)×Space (m+1)→ℝ) : Prop :=
  ∀ K : Set (Space (m+1)),IsCompact K → K⊆T →
    ∃ V : Opens (Space (m+1)),K∪frontier (D.carrier : Set (Space (m+1)))⊆V ∧
      (V : Set (Space (m+1)))⊆T ∧
      ∃ (R : (d.exteriorSpace.toSubmodule×weightedGradientSpace D.carrier p γ a)→L[ℝ]
          HkAmbient (m+1) 1 (univ : Set (Space (m+1))))
        (hR : ∀ u,IsHkJet (R u)),
        IsCanonicalCoupledH1Reading D p γ a B Ω S g d V R hR ∧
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
