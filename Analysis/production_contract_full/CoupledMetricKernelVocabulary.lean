module
public import production_contract_full.WeightedGreenSourceStatements
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! The literal small-ball local comparison inherited by coupled Green kernels.
The zero-boundary inverse is on the same actual ball; the correction is smooth
on its ENTIRE product and equality is also asserted for full distributions. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace Metric
open scoped ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.HasMetricBallDirichletComparison. -/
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

def HasMetricBallDirichletComparison {n : ℕ}
    (T : Opens (Space n)) (g : MatrixField n) (H : Space n×Space n→ℝ) : Prop :=
  ∀ (P : Space n) (r : ℝ),0<r → closedBall P r⊆(T : Set (Space n)) →
    let W : Opens (Space n) := ⟨ball P r,isOpen_ball⟩
    ∃ GB C : Space n×Space n→ℝ,
      IsDirichletMatrixKernel W (metricConductivity g) GB ∧
      ContDiffOn ℝ ∞ C ((W : Set (Space n))×ˢ(W : Set (Space n))) ∧
      (∀ x∈W,∀ y∈W,x≠y → H (x,y)-GB (x,y)=C (x,y)) ∧
      kernelDistribution W H=kernelDistribution W GB+kernelDistribution W C
end PalomarPaper
end
