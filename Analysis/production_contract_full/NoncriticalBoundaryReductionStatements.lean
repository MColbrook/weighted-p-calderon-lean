module
public import production_contract_full.ExteriorTraceVocabulary
public import production_contract_full.BoundaryVariationStatements
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! The usual matrix DN form on the full rough H1/2 space.
Its trace is the bounded classical Sobolev trace; harmonic states and
all same-trace H1 extension pairings are part of the ordinary contract.
No solution, trace or closed-range certificate is an input to the result. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.IsMatrixBoundaryForm. -/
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

def IsMatrixBoundaryForm {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (A : MatrixField (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ) : Prop :=
  (∀ atlas : SmoothBoundaryAtlas D,IsBoundedSymmetricBoundaryH12Form D atlas B) ∧
  ∃ T : Hk (m+1) 1 (D.carrier : Set (Space (m+1)))→
      Lp ℝ 2 (surfaceMeasureOn D.carrier),
    IsSurfaceH1Trace D.carrier T ∧
    ∀ f,MemBoundaryH12 D f →
      ∃ U : Hk (m+1) 1 (D.carrier : Set (Space (m+1))),
        (T U : Space (m+1)→ℝ)=ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f ∧
        IsMatrixWeakSolution D.carrier A (fun _ => 0) (hkBase U) (h1Gradient U) ∧
        (∀ V : Hk (m+1) 1 (D.carrier : Set (Space (m+1))),
          (T V : Space (m+1)→ℝ)=ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D f →
          IsMatrixWeakSolution D.carrier A (fun _ => 0) (hkBase V) (h1Gradient V) → V=U) ∧
        ∀ g,MemBoundaryH12 D g →
          ∀ V : Hk (m+1) 1 (D.carrier : Set (Space (m+1))),
            (T V : Space (m+1)→ℝ)=ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D g →
            Integrable (matrixPairDensity A (h1Gradient U) (h1Gradient V))
              (domainMeasure D.carrier) ∧
            B f g=∫ x,matrixPairDensity A (h1Gradient U) (h1Gradient V) x
              ∂domainMeasure D.carrier

/- Canonical auxiliary proof cache for PalomarPaper.HasNoncriticalHilbertReduction. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def HasNoncriticalHilbertReduction {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (p : ℝ) (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1)) : Prop :=
  (2<p → ∀ z : Lp (Space (m+1)) 2 (domainMeasure D.carrier),
    z∈weightedGradientSpace D.carrier p γ a ↔
      ∃ U : H01 D.carrier,(z : Space (m+1)→Space (m+1))
        =ᵐ[domainMeasure D.carrier]
          fun x => linearizedSqrtAction p (γ x) (a x) (h01Gradient U x)) ∧
  (p<2 → ∀ (w : Space (m+1)→ℝ) (h : Space (m+1)→Space (m+1)),
    IsWeightedCorrection D.carrier p γ a w h ↔
      MemW1p D.carrier 2 w h ∧ HasZeroTrace D.carrier 2 w h)


/- Canonical auxiliary proof cache for PalomarPaper.IsNoncriticalPrecedingBoundaryForm. -/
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

def IsNoncriticalPrecedingBoundaryForm {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (p : ℝ) (γ f0 : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ) : Prop :=
  IsWeightedBoundaryForm D p γ a (fun _ => 1) B ∨
  (2<p ∧ HasFullWeightedBoundaryVariation D p γ f0 a B) ∨
  (p<2 ∧ ∃ (O : Set (Space (m+1)))
      (η : SmoothTest (⊤ : Opens (Space (m+1)))),
    IsOpen O ∧ tsupport η.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O ∧
    EqOn η.toFun (fun _ => 1) (frontier (D.carrier : Set (Space (m+1)))) ∧
    HasLocalizedSingularBoundaryVariation D p γ f0 a O η.toFun B)

/- Canonical auxiliary proof cache for PalomarPaper.NoncriticalBoundaryReduction. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def NoncriticalBoundaryReduction : Prop :=
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (_hn : 2 ≤ m+1)
    (p : ℝ) (_hp : 1<p) (_hne : p≠2)
    (γ : Space (m+1)→ℝ) (_hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1)→ℝ) (_hf0 : ContDiff ℝ ∞ f0)
    (u : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1)),
    IsWeakSolution D.carrier p γ u a →
    SameTrace D.carrier p u f0 a (gradient f0) →
    ContinuousOn a (closure (D.carrier : Set (Space (m+1)))) →
    (∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0) →
    ∃ (Ψ : Space (m+1)→ℝ) (A : MatrixField (m+1)),
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      EqOn Ψ f0 (frontier (D.carrier : Set (Space (m+1)))) ∧
      Ψ=ᵐ[domainMeasure D.carrier]u ∧
      gradient Ψ=ᵐ[domainMeasure D.carrier]a ∧
      EqOn (gradient Ψ) a (closure (D.carrier : Set (Space (m+1)))) ∧
      IsWeakSolution D.carrier p γ Ψ (gradient Ψ) ∧
      SameTrace D.carrier p Ψ f0 (gradient Ψ) (gradient f0) ∧
      SmoothPositiveMatrix univ A ∧
      EqOn A (linearizedConductivity p γ a) (closure (D.carrier : Set (Space (m+1)))) ∧
      HasNoncriticalHilbertReduction D p γ a ∧
      (∃ B,IsMatrixBoundaryForm D A B) ∧
      ∀ B,IsNoncriticalPrecedingBoundaryForm D p γ f0 a B →
        ∀ A' : MatrixField (m+1),SmoothPositiveMatrix univ A' →
          EqOn A' (linearizedConductivity p γ a) (D.carrier : Set (Space (m+1))) →
          IsMatrixBoundaryForm D A' B

end PalomarPaper
end
