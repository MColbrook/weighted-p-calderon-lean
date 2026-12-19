module
public import Mathlib
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.StatementVocabulary
/-! Ordinary Mathlib-only quantitative literal-map companion.
The original profile/norm constructors are proved in the separate
native source chain; the analytic hypotheses here remain explicit.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.LiteralConjugatedCorrectionBallBounds. -/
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

def LiteralConjugatedCorrectionBallBounds : Prop :=
  ∀ (X Y W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace X]
    (h d Cr Cs Cm Ce L delta rho F0 : ℝ),
    0<h → 0≤Cr → 0≤Cs → 0≤Cm → 0≤Ce → 0≤L → 0≤rho → 0≤F0 →
    ∀ (R : Y →L[ℝ] X) (S : Y →L[ℝ] Y) (M : W →L[ℝ] W)
      (E : X →L[ℝ] W) (N : W→Y) (f : Y),
    ‖R‖≤Cr/h → ‖S‖≤Cs → ‖M‖≤Cm → ‖E‖≤Ce → ‖f‖≤F0 → N 0=0 →
    (∀ r : ℝ,0≤r → h^(-d)*r≤delta → ∀ u v : W,
      ‖u‖≤r → ‖v‖≤r → ‖N u-N v‖≤(L*h^(-d))*r*‖u-v‖) →
    h^(-d)*((Cm*Ce)*rho)≤delta →
    ((Cr/h)*Cs)*F0≤rho/2 →
    ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho≤1/2 →
    let T : X→X := fun v => -R (S (f+N (M (E v))))
    ‖T 0‖≤((Cr/h)*Cs)*F0 ∧
    (∀ v w : X,‖v‖≤rho → ‖w‖≤rho →
      ‖T v-T w‖≤((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho*‖v-w‖ ∧
      ‖T v-T w‖≤(1/2:ℝ)*‖v-w‖) ∧
    ∀ v : X,‖v‖≤rho → ‖T v‖≤rho

end PalomarPaper
end
