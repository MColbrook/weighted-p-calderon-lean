module
public import production_contract_full.BoundaryVariationStatements
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import production_contract_full.BoundaryKernelVocabulary
public import production_contract_full.CommonClassicalBoundarySymbolStatements
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! The manuscript's ANY smooth comparison matrix, full rough localized
smooth-kernel difference, and common FULL classical symbols on every unity
patch. The SAME variational background and boundary form precede comparison
and cutoff choices. All smooth intrinsic frontier data are included. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.HasClassicalBoundaryComparison. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := []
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

def HasClassicalBoundaryComparison {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (O : Set (Space (m+1))) (eta0 : Space (m+1) → ℝ) : Prop :=
  ∀ (A : MatrixField (m+1)),SmoothPositiveMatrix Set.univ A →
    ∀ U : Set (Space (m+1)),IsOpen U →
      EqOn A (linearizedConductivity p gamma a)
        ((D.carrier : Set (Space (m+1)))∩U) →
    ∃ Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
      IsMatrixBoundaryForm D A Bbar ∧
      ∀ theta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun⊆U∩O →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun,a x≠0) →
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport theta.toFun,eta0 x=1) →
        ∃ (K : Space (m+1) × Space (m+1) → ℝ),
          ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
          HasSmoothBoundaryKernelDifference D B Bbar theta.toFun K ∧
          ∀ (P : Space (m+1)),P∈frontier (D.carrier : Set (Space (m+1))) →
            ∀ W : Set (Space (m+1)),IsOpen W → P∈W → W⊆U∩O →
              (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩W,theta x=1) →
              CommonClassicalBoundarySymbolAtPoint D B Bbar P W

/- Canonical auxiliary proof cache for PalomarPaper.BoundarySymbolInRegularCollar. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def BoundarySymbolInRegularCollar : Prop :=
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (_hn : 2 ≤ m+1)
    (p : ℝ) (_hp : 1 < p) (_hne : p≠2)
    (gamma : Space (m+1) → ℝ) (_hgamma : SmoothPositiveWeight D.carrier gamma)
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ),
    SmoothBoundaryFunction D f →
    ∃ f0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
      (∀ P : frontier (D.carrier : Set (Space (m+1))),f0 P=f P) ∧
      ∀ (u : Space (m+1) → ℝ) (a0 : Space (m+1) → Space (m+1)),
        IsWeakSolution D.carrier p gamma u a0 →
        SameTrace D.carrier p u f0.toFun a0 (gradient f0.toFun) →
        ∃ w : Space (m+1) → ℝ,
          VariationalBackground D p gamma f0.toFun u a0 w ∧
          (∀ P : frontier (D.carrier : Set (Space (m+1))),w P=f P) ∧
          if 2 < p then
            ∃ B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
              (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
              HasFullWeightedBoundaryVariation D p gamma f0.toFun (gradient w) B ∧
              HasClassicalBoundaryComparison D p gamma (gradient w) B Set.univ (fun _=>1)
          else
            ∀ O : Set (Space (m+1)),IsOpen O → ∀ delta : ℝ,0<delta →
              (∀ x∈(D.carrier : Set (Space (m+1)))∩O,delta≤‖gradient w x‖) →
              ∀ eta : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
                tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O →
                ∃ B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
                  (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
                  HasLocalizedSingularBoundaryVariation D p gamma f0.toFun
                    (gradient w) O eta.toFun B ∧
                  HasClassicalBoundaryComparison D p gamma (gradient w) B O eta.toFun

end PalomarPaper
end
