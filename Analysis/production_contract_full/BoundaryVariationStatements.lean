module
public import production_contract_full.SingularVariationStatements
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Intrinsic smooth-frontier data and the entire-frontier consequence.
Every smooth frontier variation has a genuine compact ambient smooth lift;
the source lift is fixed before every original weak state. -/
@[expose] public noncomputable section
namespace PalomarPaper
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.VariationalBackground. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary")]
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

def VariationalBackground {m : ℕ} (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ f0 u : Space (m+1) → ℝ) (a0 : Space (m+1) → Space (m+1))
    (w : Space (m+1) → ℝ) : Prop :=
  ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
    IsWeakSolution D.carrier p γ w (gradient w) ∧
    EqOn w f0 (frontier (D.carrier : Set (Space (m+1)))) ∧
    w=ᵐ[domainMeasure D.carrier]u ∧ gradient w=ᵐ[domainMeasure D.carrier]a0 ∧
    ContDiffOn ℝ ∞ w (closure (D.carrier : Set (Space (m+1)))∩{x | gradient w x≠0})

/- Canonical auxiliary proof cache for PalomarPaper.HasWholeSingularBoundaryVariation. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary")]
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

def HasWholeSingularBoundaryVariation {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (p : ℝ) (γ f0 w : Space (m+1) → ℝ) : Prop :=
  ∃ (O V : Set (Space (m+1))) (δ : ℝ)
    (η : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
      (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ),
    IsOpen O ∧ IsOpen V ∧ frontier (D.carrier : Set (Space (m+1)))⊆V ∧ V⊆O ∧
    0 < δ ∧ (∀ x∈(D.carrier : Set (Space (m+1)))∩O,δ≤‖gradient w x‖) ∧
    tsupport η.toFun⊆O ∧ (∀ x∈V,η x=1) ∧
    HasLocalizedSingularBoundaryVariation D p γ f0 (gradient w) O η.toFun B ∧
    ∀ K : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
      ∀ (H : Space (m+1) → ℝ) (hH : Space (m+1) → Space (m+1)),
        MemW1p D.carrier p H hH →
        SameTrace D.carrier p H K.toFun hH (gradient K.toFun) →
        Tendsto (reducedEnergyQuotient D.carrier p γ f0 (gradient f0) H hH)
          (𝓝[≠] 0) (𝓝 (B (fun x => K x.val) (fun x => K x.val)))

/- Canonical auxiliary proof cache for PalomarPaper.SecondVariation. -/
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

def SecondVariation : Prop :=
  (∀ {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ),
    SmoothBoundaryFunction D f ↔
      ∃ K : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        ∀ P : frontier (D.carrier : Set (Space (m+1))),K P=f P) ∧
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (_hn : 2 ≤ m+1)
    (p : ℝ) (_hp : 1 < p) (_hne : p≠2) (γ : Space (m+1) → ℝ)
    (_hγ : SmoothPositiveWeight D.carrier γ)
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ),
    SmoothBoundaryFunction D f →
    ∃ f0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
      (∀ P : frontier (D.carrier : Set (Space (m+1))),f0 P=f P) ∧
      ∀ (u : Space (m+1) → ℝ) (a0 : Space (m+1) → Space (m+1)),
        IsWeakSolution D.carrier p γ u a0 →
        SameTrace D.carrier p u f0.toFun a0 (gradient f0.toFun) →
        ∃ w : Space (m+1) → ℝ,
          VariationalBackground D p γ f0.toFun u a0 w ∧
          (∀ P : frontier (D.carrier : Set (Space (m+1))),w P=f P) ∧
          if 2 < p then
            ∃ B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
              (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ,
              HasFullWeightedBoundaryVariation D p γ f0.toFun (gradient w) B
          else
            (∀ (O : Set (Space (m+1))),IsOpen O → ∀ δ : ℝ,0 < δ →
              (∀ x∈(D.carrier : Set (Space (m+1)))∩O,δ≤‖gradient w x‖) →
              ∀ η : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
                tsupport η.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O →
                ∃ B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
                  (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ,
                  HasLocalizedSingularBoundaryVariation D p γ f0.toFun (gradient w) O η.toFun B) ∧
            ((∀ P∈frontier (D.carrier : Set (Space (m+1))),gradient w P≠0) →
              HasWholeSingularBoundaryVariation D p γ f0.toFun w)
end PalomarPaper
end
