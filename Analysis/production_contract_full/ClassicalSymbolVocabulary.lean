module
public import production_contract_full.FractionalBoundaryVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Mathlib-only classical symbols and their actual Schwartz quantization.
All homogeneous coefficients and every mixed remainder seminorm are explicit.
The ordinary mixed-jet and classical-expansion formulas retain attribution to
the pinned OpenAICalderon/BSD-3-Clause source. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap FourierTransform
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.classicalMixedJet. -/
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

def classicalMixedJet {m : ℕ} (j l : ℕ)
    (a : Space m → Space m → ℂ) (y ξ : Space m) :=
  iteratedFDeriv ℝ j (fun y' => iteratedFDeriv ℝ l (a y') ξ) y

/- Canonical auxiliary proof cache for PalomarPaper.CompactClassicalSymbol. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

structure CompactClassicalSymbol {m : ℕ} (U K : Set (Space m))
    (order : ℤ) (a : Space m → Space m → ℂ) where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry a) (U ×ˢ univ)
  cutoff : Space m → ℝ
  cutoffSmooth : ContDiff ℝ ∞ cutoff
  cutoffZero : ∀ ξ,‖ξ‖ ≤ 1 → cutoff ξ=0
  cutoffOne : ∀ ξ,2 ≤ ‖ξ‖ → cutoff ξ=1
  coefficient : ℕ → Space m → Space m → ℂ
  coefficientSmooth : ∀ k,ContDiffOn ℝ ∞ (Function.uncurry (coefficient k)) (U ×ˢ {0}ᶜ)
  homogeneous : ∀ k y,y∈U → ∀ ξ,ξ≠0 → ∀ r : ℝ,0 < r →
    coefficient k y (r • ξ)=(r^((order : ℝ)-k)) • coefficient k y ξ
  remainder : ∀ N j l : ℕ,∃ C : ℝ,0 < C ∧ ∀ y∈K,∀ ξ : Space m,
    ‖classicalMixedJet j l
      (fun y ξ => a y ξ-cutoff ξ • ∑ k∈Finset.range N,coefficient k y ξ) y ξ‖ ≤
      C*(1+‖ξ‖)^((order : ℝ)-N-l)

/- Canonical auxiliary proof cache for PalomarPaper.IsSmoothingSymbol. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.classicalMixedJet._proof_1", "production_contract_full.ClassicalSymbolVocabulary")]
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

def IsSmoothingSymbol {m : ℕ} (a : Space m × Space m → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ j l N : ℕ,∃ C : ℝ,0 < C ∧ ∀ y ξ : Space m,
    (1+‖ξ‖)^N*
      ‖iteratedFDeriv ℝ l (fun ζ : Space m => iteratedFDeriv ℝ j
        (fun v : Space m => a (v,ζ)) y) ξ‖ ≤ C

/- Canonical auxiliary proof cache for PalomarPaper.symbolQuantization. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def symbolQuantization {m : ℕ} (a : Space m → Space m → ℂ)
    (f : 𝓢(Space m,ℂ)) (y : Space m) : ℂ :=
  ∫ ξ : Space m,Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
    a y ((2*Real.pi) • ξ)*(𝓕 f) ξ

end PalomarPaper
end
