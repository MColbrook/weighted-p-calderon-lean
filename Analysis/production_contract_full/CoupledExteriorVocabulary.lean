module
public import production_contract_full.ExteriorTraceVocabulary
public import production_contract_full.WeightedSourceVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import production_contract_full.SecondVariationStatements
public import production_contract_full.WeightedGreenSourceStatements
/-! Literal full interior weighted lift and enlarged variational form.
The two pieces are the entire outer-zero H1 class and the ENTIRE original
closed weighted-gradient space. The boundary cost is a genuine affine minimum. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.weightedLiftCost. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.IsWeightedLocalReadout._proof_1", "production_contract_full.WeightedGreenSourceStatements"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.weightedGradientRange._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_2", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_4", "production_contract_full.EnergySobolevVocabulary")]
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

def weightedLiftCost {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ)
    (γ : Space n→ℝ) (a : Space n→Space n)
    (G : Lp (Space n) 2 (domainMeasure D.carrier)) : ℝ :=
  sInf {q : ℝ | ∃ z : Lp (Space n) 2 (domainMeasure D.carrier),
    z-G∈weightedGradientSpace D.carrier p γ a ∧ q=‖z‖^2}

/- Canonical auxiliary proof cache for PalomarPaper.IsWeightedBoundaryLift. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_1", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_4", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsWeightedBoundaryLift {m : ℕ} (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (L : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      Lp (Space (m+1)) 2 (domainMeasure D.carrier)) : Prop :=
  (∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → L (f+g)=L f+L g) ∧
  (∀ c : ℝ,∀ f,MemBoundaryH12 D f → L (c • f)=c • L f) ∧
  (∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g →
    boundaryZeroExtension D f=ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D g →
      L f=L g) ∧
  (∀ A : SmoothBoundaryAtlas D,∃ C : ℝ,0≤C ∧
    ∀ f,MemBoundaryH12 D f → ‖L f‖≤C*boundaryH12AtlasNorm D A f) ∧
  (∃ χ : SmoothTest (⊤ : Opens (Space (m+1))),
    EqOn χ.toFun (fun _ => 1) (frontier (D.carrier : Set (Space (m+1)))) ∧
    (∀ x∈closure (D.carrier : Set (Space (m+1)))∩tsupport χ.toFun,a x≠0) ∧
    ∀ φ : SmoothTest (⊤ : Opens (Space (m+1))),
      L (fun x => φ (x : Space (m+1)))∈
        weightedAffineClass D.carrier p γ a
          (gradient (fun x => χ x*φ x))) ∧
  ∀ f,MemBoundaryH12 D f → weightedLiftCost D p γ a (L f)=B f f

/- Canonical auxiliary proof cache for PalomarPaper.coupledExteriorForm. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_1", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_2", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_3", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_4", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def coupledExteriorForm {m : ℕ} (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1))) (g : MatrixField (m+1))
    (tr : Hk (m+1) 1 (Ω : Set (Space (m+1)))→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ))
    (L : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (U : Hk (m+1) 1 (Ω : Set (Space (m+1))))
    (z : weightedGradientSpace D.carrier p γ a)
    (V : Hk (m+1) 1 (Ω : Set (Space (m+1))))
    (w : weightedGradientSpace D.carrier p γ a) : ℝ :=
  (∫ x,matrixPairDensity (metricConductivity g) (h1Gradient U) (h1Gradient V) x
    ∂domainMeasure Ω)+⟪L (tr U)+z.val,L (tr V)+w.val⟫_ℝ

def IsCoupledExteriorSource {m : ℕ} (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1))) (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (T : Hk (m+1) 1 (Ω : Set (Space (m+1)))→Lp ℝ 2 (surfaceMeasureOn Ω))
    (tr : Hk (m+1) 1 (Ω : Set (Space (m+1)))→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ))
    (L : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (F : Lp ℝ 2 (metricVolumeMeasure (Ω : Set (Space (m+1))) g))
    (U : Hk (m+1) 1 (Ω : Set (Space (m+1))))
    (z : weightedGradientSpace D.carrier p γ a) : Prop :=
  OuterTraceZero Ω S T U ∧
  ∀ (V : Hk (m+1) 1 (Ω : Set (Space (m+1))))
    (w : weightedGradientSpace D.carrier p γ a),OuterTraceZero Ω S T V →
      Integrable (matrixPairDensity (metricConductivity g) (h1Gradient U) (h1Gradient V))
        (domainMeasure Ω) ∧
      Integrable (fun x => F x*hkBase V x)
        (metricVolumeMeasure (Ω : Set (Space (m+1))) g) ∧
      coupledExteriorForm D p γ a Ω g tr L U z V w=
        ∫ x,F x*hkBase V x ∂metricVolumeMeasure (Ω : Set (Space (m+1))) g

end PalomarPaper
end
