module
public import production_contract_full.FractionalBoundaryVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Literal smooth-kernel difference on the full rough boundary carrier.
Both slots use the same actual cutoff. Integrals use the true Hausdorff
surface measure; smooth output is an actual ambient smooth function. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.cutoffBoundaryValue. -/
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

def cutoffBoundaryValue {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (theta : Space (m+1)→ℝ)
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ) :
    frontier (D.carrier : Set (Space (m+1)))→ℝ :=
  fun x => theta x.val*f x

/- Canonical auxiliary proof cache for PalomarPaper.boundaryKernelReading. -/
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

def boundaryKernelReading {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (K : Space (m+1)×Space (m+1)→ℝ)
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ) (x : Space (m+1)) : ℝ :=
  ∫ y,K (x,y)*boundaryZeroExtension D f y ∂boundarySurfaceMeasure D

/- Canonical auxiliary proof cache for PalomarPaper.HasSmoothBoundaryKernelDifference. -/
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

def HasSmoothBoundaryKernelDifference {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (theta : Space (m+1)→ℝ) (K : Space (m+1)×Space (m+1)→ℝ) : Prop :=
  ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
  (∀ f,MemBoundaryH12 D f → MemBoundaryH12 D (cutoffBoundaryValue D theta f)) ∧
  (∀ f,MemBoundaryH12 D f → ∀ x,
    Integrable (fun y => K (x,y)*boundaryZeroExtension D f y) (boundarySurfaceMeasure D)) ∧
  (∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g →
    Integrable (fun x => boundaryZeroExtension D f x*boundaryKernelReading D K g x)
      (boundarySurfaceMeasure D) ∧
    B (cutoffBoundaryValue D theta f) (cutoffBoundaryValue D theta g)-
      Bbar (cutoffBoundaryValue D theta f) (cutoffBoundaryValue D theta g)=
        ∫ x,boundaryZeroExtension D f x*boundaryKernelReading D K g x
          ∂boundarySurfaceMeasure D) ∧
  ∀ f,MemBoundaryH12 D f → ∃ u : Space (m+1)→ℝ,ContDiff ℝ ∞ u ∧
    ∀ g,MemBoundaryH12 D g →
      Integrable (fun x => u x*boundaryZeroExtension D g x) (boundarySurfaceMeasure D) ∧
      B (cutoffBoundaryValue D theta f) (cutoffBoundaryValue D theta g)-
        Bbar (cutoffBoundaryValue D theta f) (cutoffBoundaryValue D theta g)=
          ∫ x,u x*boundaryZeroExtension D g x ∂boundarySurfaceMeasure D

end PalomarPaper
end
