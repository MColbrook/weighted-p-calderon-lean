module
public import production_contract_full.CoupledExteriorVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.LocalGreenScalingVocabulary
public import production_contract_full.LocalGreenSingularityStatements
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import production_contract_full.SecondVariationStatements
/-! Full Hilbert realization of the rough outer-zero-trace jet carrier and
literal enlarged weighted form. Every operator is an OUTPUT with its full
carrier/integral/Riesz identity; no solution or matching certificate is assumed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.IsOuterJetModel. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsSurfaceH1Trace._proof_1", "production_contract_full.ExteriorTraceVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsOuterJetModel {n : ℕ} (Ω : Opens (Space n)) (S : Set (Space n))
    (T : Hk n 1 (Ω : Set (Space n))→Lp ℝ 2 (surfaceMeasureOn Ω))
    (J : ClosedSubmodule ℝ (HkAmbient n 1 (Ω : Set (Space n)))) : Prop :=
  ∀ U : HkAmbient n 1 (Ω : Set (Space n)),
    U∈J.toSubmodule ↔ ∃ h : IsHkJet U,OuterTraceZero Ω S T ⟨U,h⟩

/- Canonical auxiliary proof cache for PalomarPaper.outerJetReadout. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsSurfaceH1Trace._proof_1", "production_contract_full.ExteriorTraceVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def outerJetReadout {n : ℕ} (Ω : Opens (Space n)) (S : Set (Space n))
    (T : Hk n 1 (Ω : Set (Space n))→Lp ℝ 2 (surfaceMeasureOn Ω))
    (J : ClosedSubmodule ℝ (HkAmbient n 1 (Ω : Set (Space n))))
    (hJ : IsOuterJetModel Ω S T J) (U : J.toSubmodule) : Hk n 1 (Ω : Set (Space n)) :=
  ⟨U.val,((hJ U.val).mp U.property).choose⟩

/- Canonical auxiliary proof cache for PalomarPaper.IsCoupledExteriorHilbertSource. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_1", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_2", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_3", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_4", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_1", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_2", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.dilatedProductDistribution._proof_1", "production_contract_full.LocalGreenScalingVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.fluxDerivative._proof_6", "production_contract_full.MatrixKernelVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsCoupledExteriorHilbertSource {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1))) (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (T : Hk (m+1) 1 (Ω : Set (Space (m+1)))→Lp ℝ 2 (surfaceMeasureOn Ω))
    (tr : Hk (m+1) 1 (Ω : Set (Space (m+1)))→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ))
    (J : ClosedSubmodule ℝ (HkAmbient (m+1) 1 (Ω : Set (Space (m+1)))))
    (hJ : IsOuterJetModel Ω S T J)
    (L : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (b : (J.toSubmodule×weightedGradientSpace D.carrier p γ a)→L[ℝ]
      StrongDual ℝ (J.toSubmodule×weightedGradientSpace D.carrier p γ a))
    (Q : StrongDual ℝ J.toSubmodule→L[ℝ]
      (J.toSubmodule×weightedGradientSpace D.carrier p γ a)) : Prop :=
  IsSurfaceH1Trace Ω T ∧ IsInnerH12Trace D Ω T tr ∧
  IsWeightedBoundaryLift D p γ a B L ∧
  (∀ u v : J.toSubmodule×weightedGradientSpace D.carrier p γ a,
    Integrable (matrixPairDensity (metricConductivity g)
      (h1Gradient (outerJetReadout Ω S T J hJ u.1))
      (h1Gradient (outerJetReadout Ω S T J hJ v.1))) (domainMeasure Ω) ∧
    b u v=coupledExteriorForm D p γ a Ω g tr L
      (outerJetReadout Ω S T J hJ u.1) u.2
      (outerJetReadout Ω S T J hJ v.1) v.2) ∧
  (∀ u v,b u v=b v u) ∧
  (∃ c : ℝ,0<c ∧ ∀ u,c*‖u‖^2≤b u u) ∧
  (∀ ell : StrongDual ℝ J.toSubmodule,∀ v,b (Q ell) v=ell v.1) ∧
  ∀ (ell : StrongDual ℝ J.toSubmodule)
    (u : J.toSubmodule×weightedGradientSpace D.carrier p γ a),
    (∀ v,b u v=ell v.1) → u=Q ell

end PalomarPaper
end
