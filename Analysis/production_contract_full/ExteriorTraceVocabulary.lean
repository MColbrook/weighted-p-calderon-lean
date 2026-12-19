module
public import production_contract_full.VariationalBoundaryVocabulary
public import production_contract_full.EnergySobolevVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.WeightedSourceVocabulary
/-! Full rough surface trace and partial outer-zero-trace exterior H1.
The trace is characterized by bounded linearity and EVERY compact smooth
classical value. No inner trace is set to zero; no native carrier is imported. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.surfaceMeasureOn. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.boundarySurfaceMeasure._proof_1", "production_contract_full.FractionalBoundaryVocabulary")]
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

def surfaceMeasureOn {n : ℕ} (Ω : Opens (Space n)) : Measure (Space n) :=
  (Measure.euclideanHausdorffMeasure (n-1)).restrict (frontier (Ω : Set (Space n)))

/- Canonical auxiliary proof cache for PalomarPaper.IsSurfaceH1Trace. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsWeightedCorrection._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsSurfaceH1Trace {n : ℕ} (Ω : Opens (Space n))
    (T : Hk n 1 (Ω : Set (Space n))→Lp ℝ 2 (surfaceMeasureOn Ω)) : Prop :=
  (∀ U V W : Hk n 1 (Ω : Set (Space n)),W.val=U.val+V.val → T W=T U+T V) ∧
  (∀ c : ℝ,∀ U W : Hk n 1 (Ω : Set (Space n)),W.val=c • U.val → T W=c • T U) ∧
  (∃ C : ℝ,0≤C ∧ ∀ U,‖T U‖≤C*hkNorm U) ∧
  ∀ (φ : SmoothTest (⊤ : Opens (Space n))) (U : Hk n 1 (Ω : Set (Space n))),
    hkBase U=ᵐ[domainMeasure Ω] φ.toFun →
      (T U : Space n→ℝ)=ᵐ[surfaceMeasureOn Ω] φ.toFun

/- Canonical auxiliary proof cache for PalomarPaper.IsInnerH12Trace. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsInnerH12Trace {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (Ω : Opens (Space (m+1)))
    (T : Hk (m+1) 1 (Ω : Set (Space (m+1)))→Lp ℝ 2 (surfaceMeasureOn Ω))
    (tr : Hk (m+1) 1 (Ω : Set (Space (m+1)))→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)) : Prop :=
  (∀ U,MemBoundaryH12 D (tr U) ∧
    boundaryZeroExtension D (tr U)=ᵐ[boundarySurfaceMeasure D]
      (T U : Space (m+1)→ℝ)) ∧
  ∀ A : SmoothBoundaryAtlas D,∃ C : ℝ,0≤C ∧
    ∀ U,boundaryH12AtlasNorm D A (tr U)≤C*hkNorm U

/- Canonical auxiliary proof cache for PalomarPaper.OuterTraceZero. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsWeightedCorrection._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def OuterTraceZero {n : ℕ} (Ω : Opens (Space n)) (S : Set (Space n))
    (T : Hk n 1 (Ω : Set (Space n))→Lp ℝ 2 (surfaceMeasureOn Ω))
    (U : Hk n 1 (Ω : Set (Space n))) : Prop :=
  (T U : Space n→ℝ)=ᵐ[(surfaceMeasureOn Ω).restrict S] fun _ => 0

def PartialOuterH1 {n : ℕ} (Ω : Opens (Space n)) (S : Set (Space n))
    (T : Hk n 1 (Ω : Set (Space n))→Lp ℝ 2 (surfaceMeasureOn Ω)) :=
  {U : Hk n 1 (Ω : Set (Space n)) // OuterTraceZero Ω S T U}

end PalomarPaper
end
