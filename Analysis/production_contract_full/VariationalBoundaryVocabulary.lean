module
public import production_contract_full.EnergySobolevVocabulary
public import production_contract_full.FractionalBoundaryVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Ordinary projected boundary energy and the full preceding weighted forms.
The infimum is over the actual affine weighted-gradient space. A single real
regular cutoff fixes the lift before every smooth boundary variation. The
form acts on all rough H^(1/2) representatives and is explicitly bounded,
bilinear, symmetric, positive and invariant under surface almost-everywhere
equality. Codex AI; weighted-form attribution retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.weightedBoundaryCost. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.weightedGradientRange._proof_1", "production_contract_full.EnergySobolevVocabulary")]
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

def weightedBoundaryCost {n : ℕ} (Ω : TopologicalSpace.Opens (Space n))
    (p : ℝ) (γ : Space n → ℝ) (a hH : Space n → Space n) : ℝ :=
  sInf {q : ℝ | ∃ z∈weightedAffineClass Ω p γ a hH,q=‖z‖^2}

/- Canonical auxiliary proof cache for PalomarPaper.IsWeightedBoundaryForm. -/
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

def IsWeightedBoundaryForm {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (η : Space (m+1) → ℝ)
    (B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
      (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧
    (∃ A : SmoothBoundaryAtlas D,IsBoundedSymmetricBoundaryH12Form D A B) ∧
    (∀ f,MemBoundaryH12 D f → 0 ≤ B f f) ∧
    ∃ (χ : Space (m+1) → ℝ) (V : Set (Space (m+1))),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ IsOpen V ∧
      frontier (D.carrier : Set (Space (m+1)))∩tsupport η⊆V ∧
      (∀ x∈V,χ x=1) ∧
      (∀ x∈closure (D.carrier : Set (Space (m+1)))∩tsupport χ,a x≠0) ∧
      ∀ H : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        B (fun x => H x.val) (fun x => H x.val)=
          weightedBoundaryCost D.carrier p γ a (gradient (fun x => χ x*η x*H x))

end PalomarPaper
end
