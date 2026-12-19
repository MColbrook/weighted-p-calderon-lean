module
public import production_contract_full.WeightedSourceVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.BoundaryHolderVocabulary
/-! Full matrix/Lebesgue source-kernel contracts. The local correction is smooth
on the entire product, with off-diagonal function equality and actual LF equality.
No diagonal value convention is mistaken for a pointwise smooth difference. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff Distributions
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.IsWeightedLocalReadout. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasZeroTrace._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.IsWeightedCorrection._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.weightedGradientRange._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_2", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_4", "production_contract_full.EnergySobolevVocabulary")]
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

def IsWeightedLocalReadout {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n) (V : Set (Space n))
    (I : weightedGradientSpace D.carrier p γ a → Hk n 1 V) : Prop :=
  IsBoundedHkMap V I ∧
  ∀ (φ : SmoothTest D.carrier) (z : weightedGradientSpace D.carrier p γ a),
    ((z.val : Lp (Space n) 2 (domainMeasure D.carrier)) : Space n → Space n)
      =ᵐ[domainMeasure D.carrier]
        (fun x => linearizedSqrtAction p (γ x) (a x) (gradient φ.toFun x)) →
    hkBase (I z) =ᵐ[volume.restrict V] φ.toFun ∧
      h1Gradient (I z) =ᵐ[volume.restrict V] gradient φ.toFun

/- Canonical auxiliary proof cache for PalomarPaper.IsLocalMatrixSource. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasZeroTrace._proof_1", "production_contract_full.StatementVocabulary")]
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

def IsLocalMatrixSource {n : ℕ} (V : Opens (Space n)) (A : MatrixField n)
    (F : Space n → ℝ) (U : Hk n 1 (V : Set (Space n))) : Prop :=
  ∀ φ : SmoothTest V,
    Integrable (matrixPairDensity A (h1Gradient U) (gradient φ.toFun))
      (domainMeasure V) ∧
    Integrable (fun x => F x*φ x) (domainMeasure V) ∧
    (∫ x,matrixPairDensity A (h1Gradient U) (gradient φ.toFun) x
      ∂domainMeasure V)=∫ x,F x*φ x ∂domainMeasure V

/- Canonical auxiliary proof cache for PalomarPaper.HasSmallRoomDirichletComparison. -/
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

def HasSmallRoomDirichletComparison {n : ℕ} (R : Opens (Space n))
    (A : MatrixField n) (G : Space n × Space n → ℝ) : Prop :=
  ∀ W : Opens (Space n),closure (W : Set (Space n)) ⊆ R →
    ∃ (GB H : Space n × Space n → ℝ),
      IsDirichletMatrixKernel W A GB ∧
      ContDiffOn ℝ ∞ H ((W : Set (Space n)) ×ˢ (W : Set (Space n))) ∧
      (∀ x∈W,∀ y∈W,x≠y → G (x,y)-GB (x,y)=H (x,y)) ∧
      kernelDistribution W G=kernelDistribution W GB+kernelDistribution W H

/- Canonical auxiliary proof cache for PalomarPaper.HasSuperquadraticGreenSource. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.HasZeroTrace._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsWeightedCorrection._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.IsWeightedLocalReadout._proof_1", "production_contract_full.WeightedGreenSourceStatements"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.weightedGradientRange._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_1", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_2", "production_contract_full.EnergySobolevVocabulary"), ("PalomarPaper.weightedGradientSpace._proof_4", "production_contract_full.EnergySobolevVocabulary")]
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

def HasSuperquadraticGreenSource {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n) (R : Opens (Space n))
    (G : Space n × Space n → ℝ) : Prop :=
  ∃ T : ∀ K : Set (Space n),IsCompact K → K ⊆ R →
      Lp ℝ 2 (domainMeasure D.carrier) →L[ℝ]
        weightedGradientSpace D.carrier p γ a,
    (∀ (K : Set (Space n)) (hK : IsCompact K) (hKR : K ⊆ R)
      (F : Lp ℝ 2 (domainMeasure D.carrier)),
      (∀ᵐ x ∂domainMeasure D.carrier,x∉K → F x=0) →
      (∀ φ : SmoothTest D.carrier,
        Integrable (fun x => ⟪(T K hK hKR F).val x,
          linearizedSqrtAction p (γ x) (a x) (gradient φ.toFun x)⟫_ℝ)
          (domainMeasure D.carrier) ∧
        (∫ x,⟪(T K hK hKR F).val x,
          linearizedSqrtAction p (γ x) (a x) (gradient φ.toFun x)⟫_ℝ
            ∂domainMeasure D.carrier)=∫ x,F x*φ x ∂domainMeasure D.carrier) ∧
      ∀ z : weightedGradientSpace D.carrier p γ a,
        (∀ φ : SmoothTest D.carrier,
          (∫ x,⟪z.val x,linearizedSqrtAction p (γ x) (a x)
            (gradient φ.toFun x)⟫_ℝ ∂domainMeasure D.carrier)=
              ∫ x,F x*φ x ∂domainMeasure D.carrier) → z=T K hK hKR F) ∧
    (∀ (K L : Set (Space n)) (hK : IsCompact K) (hL : IsCompact L)
      (hKR : K ⊆ R) (hLR : L ⊆ R),
      ∃ (V : Opens (Space n)) (I : weightedGradientSpace D.carrier p γ a →
          Hk n 1 (V : Set (Space n))),
        K∪L ⊆ V ∧ closure (V : Set (Space n)) ⊆ R ∧
        IsWeightedLocalReadout D p γ a (V : Set (Space n)) I ∧
        ∀ F : Lp ℝ 2 (domainMeasure D.carrier),
          (∀ᵐ x ∂domainMeasure D.carrier,x∉K → F x=0) →
          IsLocalMatrixSource V (linearizedConductivity p γ a) F (I (T K hK hKR F)) ∧
          (∀ᵐ x ∂domainMeasure V,
            Integrable (fun y => G (x,y)*F y) (domainMeasure D.carrier) ∧
            hkBase (I (T K hK hKR F)) x=
              ∫ y,G (x,y)*F y ∂domainMeasure D.carrier) ∧
          ∀ z : weightedGradientSpace D.carrier p γ a,
            Integrable (fun x => F x*hkBase (I z) x) (domainMeasure D.carrier) ∧
            ⟪T K hK hKR F,z⟫_ℝ=
              ∫ x,F x*hkBase (I z) x ∂domainMeasure D.carrier)

/- Canonical auxiliary proof cache for PalomarPaper.HasSingularGreenSource. -/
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

def HasSingularGreenSource {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n) (R : Opens (Space n))
    (G : Space n × Space n → ℝ) : Prop :=
  ∃ S : Lp ℝ 2 (domainMeasure D.carrier) → H01 D.carrier,
    IsBoundedHkMap (D.carrier : Set (Space n)) (fun F => (S F).val) ∧
    (∀ F : Lp ℝ 2 (domainMeasure D.carrier),
      IsSingularWeightedSourceSolution D.carrier p γ a F (S F) ∧
      ∀ U : H01 D.carrier,
        IsSingularWeightedSourceSolution D.carrier p γ a F U → U=S F) ∧
    ∀ (K : Set (Space n)) (hK : IsCompact K) (hKR : K ⊆ R)
      (F : Lp ℝ 2 (domainMeasure D.carrier)),
      (∀ᵐ x ∂domainMeasure D.carrier,x∉K → F x=0) →
      ∀ᵐ x ∂domainMeasure R,
        Integrable (fun y => G (x,y)*F y) (domainMeasure D.carrier) ∧
        h01Base (S F) x=∫ y,G (x,y)*F y ∂domainMeasure D.carrier

/- Canonical auxiliary proof cache for PalomarPaper.WeightedGreenSourceProperties. -/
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

def WeightedGreenSourceProperties {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n) (Γ : Set (Space n)) : Prop :=
  ∃ (R : Opens (Space n)) (G : Space n × Space n → ℝ),
    (R : Set (Space n))=boundaryJoinedRegular (D.carrier : Set (Space n)) a Γ ∧
    MatrixKernelProperties R (linearizedConductivity p γ a) G
      (kernelDistribution R G) ∧
    HasSmallRoomDirichletComparison R (linearizedConductivity p γ a) G ∧
    if 2<p then HasSuperquadraticGreenSource D p γ a R G
    else HasSingularGreenSource D p γ a R G

/- Canonical auxiliary proof cache for PalomarPaper.WeightedGreenSource. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def WeightedGreenSource : Prop :=
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)),2 ≤ m+1 →
  ∀ (p : ℝ),1<p → p≠2 →
  ∀ (γ f0 u : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1)),
    SmoothPositiveWeight D.carrier γ → ContDiff ℝ ∞ f0 →
    IsWeakSolution D.carrier p γ u a →
    SameTrace D.carrier p u f0 a (gradient f0) →
    ContinuousOn a (closure (D.carrier : Set (Space (m+1)))) →
    ∀ Γ : Set (Space (m+1)),Γ ⊆ frontier (D.carrier : Set (Space (m+1))) →
      (∀ P∈Γ,a P≠0) → WeightedGreenSourceProperties D p γ a Γ

end PalomarPaper
end
