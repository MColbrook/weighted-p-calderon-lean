module
public import production_contract_full.EnergySobolevVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Mathlib-only bounded graph readouts, genuine singular variational sources,
and Dirichlet inverse kernels. Every test, weak identity, critical constraint
and finite-energy condition is ordinary mathematics. No source or regularity
certificate is an input to the eventual existence theorem.
Codex AI; original weighted form attribution retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.IsBoundedHkMap. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsBoundedHkMap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n k : ℕ} (Ω : Set (Space n)) (I : X → Hk n k Ω) : Prop :=
  (∀ x y,(I (x+y)).val=(I x).val+(I y).val) ∧
  (∀ c : ℝ,∀ x,(I (c • x)).val=c • (I x).val) ∧
  ∃ C : ℝ,0 ≤ C ∧ ∀ x,hkNorm (I x) ≤ C*‖x‖

/- Canonical auxiliary proof cache for PalomarPaper.IsSingularWeightedSourceSolution. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsSingularWeightedSourceSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (F : Lp ℝ 2 (domainMeasure Ω)) (U : H01 Ω) : Prop :=
  IsWeightedCorrection Ω p γ a (h01Base U) (h01Gradient U) ∧
    ∀ V : H01 Ω,IsWeightedCorrection Ω p γ a (h01Base V) (h01Gradient V) →
      Integrable (fun x => ⟪h01Gradient U x,
        fluxDerivative p (γ x) (a x) (h01Gradient V x)⟫_ℝ) (domainMeasure Ω) ∧
      Integrable (fun x => F x*h01Base V x) (domainMeasure Ω) ∧
      (∫ x,⟪h01Gradient U x,fluxDerivative p (γ x) (a x)
          (h01Gradient V x)⟫_ℝ ∂domainMeasure Ω)=
        ∫ x,F x*h01Base V x ∂domainMeasure Ω

/- Canonical auxiliary proof cache for PalomarPaper.IsDirichletMatrixKernel. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.IsWeightedCorrection._proof_1", "production_contract_full.EnergySobolevVocabulary")]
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

def IsDirichletMatrixKernel {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (A : MatrixField n) (G : Space n × Space n → ℝ) : Prop :=
  MatrixKernelProperties Ω A G (kernelDistribution Ω G) ∧
    ∀ φ : SmoothTest Ω,∃ U : H01 Ω,
      IsMatrixWeakSolution Ω A φ (h01Base U) (h01Gradient U) ∧
      (∀ V : H01 Ω,IsMatrixWeakSolution Ω A φ (h01Base V) (h01Gradient V) → V=U) ∧
      ∀ᵐ x ∂domainMeasure Ω,
        Integrable (fun y => G (x,y)*φ y) (domainMeasure Ω) ∧
        h01Base U x=∫ y,G (x,y)*φ y ∂domainMeasure Ω

end PalomarPaper
end
