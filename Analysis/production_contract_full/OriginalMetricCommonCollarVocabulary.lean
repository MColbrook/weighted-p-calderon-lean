module
public import production_contract_full.NormalJetBoundaryVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Constructed common-collar geometry for ONE chosen genuine original family.
Both actual product-strip charts, physical enlargements, exterior identification
and smooth metric matching are outputs, never comparison hypotheses. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Metric
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.normalStrip. -/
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

def normalStrip {m : ℕ} (D : SmoothBoundedDomain (m+1)) (l u : ℝ) :
    Set (frontier (D.carrier : Set (Space (m+1)))×ℝ) := univ×ˢIoo l u

/- Canonical auxiliary proof cache for PalomarPaper.OriginalMetricCommonCollar. -/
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

structure OriginalMetricCommonCollar {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardNormalFamily D g₁ g₂) where
  delta : ℝ
  delta_pos : 0<delta
  exterior : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))
  exterior_smooth : ContDiff ℝ ∞ exterior
  inverse_smooth : ContDiff ℝ ∞ exterior.symm
  source_bounded : Bornology.IsBounded exterior.source
  target_bounded : Bornology.IsBounded exterior.target
  source_parameter : exterior.source=
    boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ '' normalStrip D (-delta/2) 0
  target_parameter : exterior.target=
    boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ '' normalStrip D (-delta/2) 0
  same_foot_time : ∀ x : frontier (D.carrier : Set (Space (m+1))),∀ t∈Ioo (-delta/2) 0,
    exterior (boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ (x,t))=
      boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ (x,t)
  strip_homeomorph₁ : normalStrip D (-delta) delta ≃ₜ
    (boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ '' normalStrip D (-delta) delta)
  strip_homeomorph₂ : normalStrip D (-delta) delta ≃ₜ
    (boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ '' normalStrip D (-delta) delta)
  strip_reading₁ : ∀ q,(strip_homeomorph₁ q : Space (m+1))=
    boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ q
  strip_reading₂ : ∀ q,(strip_homeomorph₂ q : Space (m+1))=
    boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ q
  enlarged₁ : SmoothBoundedDomain (m+1)
  enlarged₂ : SmoothBoundedDomain (m+1)
  closure_inside₁ : closure (D.carrier : Set (Space (m+1)))⊆enlarged₁.carrier
  closure_inside₂ : closure (D.carrier : Set (Space (m+1)))⊆enlarged₂.carrier
  exterior_eq₁ : exterior.source=
    (enlarged₁.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1)))
  exterior_eq₂ : exterior.target=
    (enlarged₂.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1)))
  frontier_eq₁ : frontier exterior.source=
    frontier (D.carrier : Set (Space (m+1)))∪frontier (enlarged₁.carrier : Set (Space (m+1)))
  frontier_eq₂ : frontier exterior.target=
    frontier (D.carrier : Set (Space (m+1)))∪frontier (enlarged₂.carrier : Set (Space (m+1)))
  fixes_frontier : EqOn exterior id (frontier (D.carrier : Set (Space (m+1))))
  metric₂ : MatrixField (m+1)
  metric_smooth₂ : SmoothPositiveMatrix univ metric₂
  room₁ : Set (Space (m+1))
  room₂ : Set (Space (m+1))
  room_open₁ : IsOpen room₁
  room_open₂ : IsOpen room₂
  room_contains₁ : frontier (D.carrier : Set (Space (m+1)))∪exterior.source⊆room₁
  room_contains₂ : frontier (D.carrier : Set (Space (m+1)))∪exterior.target⊆room₂
  room_regular : room₁⊆F.room
  target_room_subset : room₂⊆room₁
  original_metric₁ : EqOn F.model₁ g₁ ((D.carrier : Set (Space (m+1)))∩room₁)
  original_metric₂ : EqOn metric₂ g₂ ((D.carrier : Set (Space (m+1)))∩room₂)
  metric_pullback : EqOn F.model₁ (pullbackMetric metric₂ exterior) exterior.source

end PalomarPaper
end
