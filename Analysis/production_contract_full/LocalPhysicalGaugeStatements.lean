module
public import production_contract_full.BoundaryNormalGaugeVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.BoundaryHolderVocabulary
public import production_contract_full.LocalGreenSingularityStatements
/-! Both literal alternatives of manuscript Lemma 6.2 in pure vocabulary.
The isometry, boundary fixing/inside preservation and original Dirichlet and
nonlinear outward flux are retained as actual hypotheses. No initial DF=Id,
raw equality of metric matrices or desired scalar/background conclusion is input.
Codex AI; actual source gauge proofs retain their attribution. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ContDiff InnerProductSpace Gradient Topology
set_option autoImplicit false
/- Canonical auxiliary proof cache for PalomarPaper.BoundaryGaugeIdentity. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_1", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_2", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary")]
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

def BoundaryGaugeIdentity : Prop :=
  ∀ {m : ℕ}
(hn : 2 < m+1) (p : ℝ) (hp : 1 < p)
    (D : SmoothBoundedDomain (m+1)) (U V : Set (Space (m+1))) (hU : IsOpen U) (hV : IsOpen V)
    (γs γt us ut : Space (m+1) → ℝ)
    (hγs : ContDiffOn ℝ ∞ γs U) (hγt : ContDiffOn ℝ ∞ γt V)
    (hus : ContDiffOn ℝ ∞ us U) (hut : ContDiffOn ℝ ∞ ut V)
    (hγspos : ∀ x ∈ U, 0 < γs x) (hγtpos : ∀ x ∈ V, 0 < γt x)
    (hns : ∀ x ∈ U, gradient us x ≠ 0) (hnt : ∀ x ∈ V, gradient ut x ≠ 0)
    (heqs : ∀ φ : SmoothTest ⟨U ∩ (D.carrier : Set (Space (m+1))),hU.inter D.carrier.isOpen⟩,
      (∫ x : Space (m+1), ⟪nonlinearFlux p (γs x) (gradient us x), gradient (φ : Space (m+1) → ℝ) x⟫_ℝ) = 0)
    (heqt : ∀ φ : SmoothTest ⟨V ∩ (D.carrier : Set (Space (m+1))),hV.inter D.carrier.isOpen⟩,
      (∫ x : Space (m+1), ⟪nonlinearFlux p (γt x) (gradient ut x), gradient (φ : Space (m+1) → ℝ) x⟫_ℝ) = 0)
    (F : Space (m+1) → Space (m+1)) (hF : ContDiffOn ℝ ∞ F U) (hMap : MapsTo F U V)
    (hInterior : MapsTo F (U ∩ (D.carrier : Set (Space (m+1)))) (D.carrier : Set (Space (m+1)))) (hfix : EqOn F id (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (pullbackMetric (linearizedMetric p γt (gradient ut)) F) (U ∩ (D.carrier : Set (Space (m+1)))))
    (hDir : EqOn us ut (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (hFlux : EqOn (boundaryNonlinearNormalFlux D p γs us)
      (boundaryNonlinearNormalFlux D p γt ut) (U ∩ frontier (D.carrier : Set (Space (m+1)))))
    (P : Space (m+1)) (hPU : P ∈ U) (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))),
    ∃ W : Set (Space (m+1)), IsOpen W ∧ P ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ (D.carrier : Set (Space (m+1)))) ∧
      EqOn F id (W ∩ (D.carrier : Set (Space (m+1)))) ∧ EqOn us ut (W ∩ (D.carrier : Set (Space (m+1)))) ∧ EqOn γs γt (W ∩ (D.carrier : Set (Space (m+1))))


/- Canonical auxiliary proof cache for PalomarPaper.OverlapGaugeIdentity. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.HasZeroTrace._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary")]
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

def OverlapGaugeIdentity : Prop :=
  ∀ {n : ℕ}
(hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (Vs Ut : TopologicalSpace.Opens (Space n))
    (γs γt us ut : Space n → ℝ)
    (hγs : ContDiffOn ℝ ∞ γs (Vs : Set (Space n)))
    (hγt : ContDiffOn ℝ ∞ γt (Ut : Set (Space n)))
    (hus : ContDiffOn ℝ ∞ us (Vs : Set (Space n)))
    (hut : ContDiffOn ℝ ∞ ut (Ut : Set (Space n)))
    (hγspos : ∀ x ∈ Vs, 0 < γs x) (hγtpos : ∀ x ∈ Ut, 0 < γt x)
    (hns : ∀ x ∈ Vs, gradient us x ≠ 0) (hnt : ∀ x ∈ Ut, gradient ut x ≠ 0)
    (heqs : ∀ φ : SmoothTest Vs,
      (∫ x : Space n, ⟪nonlinearFlux p (γs x) (gradient us x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (heqt : ∀ φ : SmoothTest Ut,
      (∫ x : Space n, ⟪nonlinearFlux p (γt x) (gradient ut x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F (Vs : Set (Space n)))
    (hMap : MapsTo F (Vs : Set (Space n)) (Ut : Set (Space n)))
    (hmetric : EqOn (linearizedMetric p γs (gradient us))
      (pullbackMetric (linearizedMetric p γt (gradient ut)) F) (Vs : Set (Space n)))
    (O : Set (Space n)) (hO : IsOpen O) (hOV : O ⊆ Vs)
    (hFknown : EqOn F id O) (huknown : EqOn us ut O)
    (P : Space n) (hPV : P ∈ Vs) (hPO : P ∈ closure O),
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ Vs ∧ IsConnected (Metric.ball P r) ∧ EqOn F id (Metric.ball P r) ∧
      EqOn us ut (Metric.ball P r) ∧ EqOn γs γt (Metric.ball P r)

end PalomarPaper
end
