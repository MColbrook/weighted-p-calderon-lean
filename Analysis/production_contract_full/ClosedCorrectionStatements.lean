module
public import production_contract_full.ApproximationVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.BoundaryNormalGaugeVocabulary
public import production_contract_full.RightInverseVocabulary
/-! Literal finite-wave correction and entire-closed-room bounds.
These are ordinary Mathlib-only formulas. Native Hh/source selection
and its exact identifications remain in the separate proof bridge.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.correctedProfileCoordinates. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.baseFlatten._proof_1", "production_contract_full.RightInverseVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def correctedProfileCoordinates {n : ℕ} (p h : ℝ)
    (ell theta : Space (n+2)×ℝ→ℝ) (x : Space (n+2)) : Space (n+2) :=
  WithLp.toLp 2 (fun i =>
    if i=0 then x 0+h*ell (x,h)+h*Real.log (profileRadius p (x 1/h+theta (x,h)))
    else if i=1 then -h*inverseProfilePhase p (x 1/h+theta (x,h))/Real.sqrt (p-1)
    else x i)

/- Canonical auxiliary proof cache for PalomarPaper.correctedFiniteWave. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.baseFlatten._proof_1", "production_contract_full.RightInverseVocabulary")]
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

def correctedFiniteWave {n : ℕ} (p h : ℝ)
    (ell theta : Space (n+2)×ℝ→ℝ) (W : Space (n+2)×ℝ→ℝ)
    (r : Space (n+2)→ℝ) (x : Space (n+2)) : ℝ :=
  approximationWave h 0 1 (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) W x+
    Real.exp (correctedProfileCoordinates p h ell theta x 0/h)*
      r (correctedProfileCoordinates p h ell theta x)

/- Canonical auxiliary proof cache for PalomarPaper.relativeCorrectionGradient. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.baseFlatten._proof_1", "production_contract_full.RightInverseVocabulary"), ("PalomarPaper.relativeGradient._proof_1", "production_contract_full.RightInverseVocabulary")]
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

def relativeCorrectionGradient {n : ℕ} (h : ℝ)
    (r : Space (n+2)→ℝ) (y : Space (n+2)) : Space (n+2) :=
  r y • EuclideanSpace.single (0 : Fin (n+2)) 1+h • _root_.gradient r y

/- Canonical auxiliary proof cache for PalomarPaper.ClosedFiniteNonlinearCorrections. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.baseFlatten._proof_1", "production_contract_full.RightInverseVocabulary"), ("PalomarPaper.boundaryOutwardUnitNormal._proof_1", "production_contract_full.BoundaryNormalGaugeVocabulary"), ("PalomarPaper.boundaryOutwardUnitNormal._proof_2", "production_contract_full.BoundaryNormalGaugeVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.relativeGradient._proof_1", "production_contract_full.RightInverseVocabulary")]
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

def ClosedFiniteNonlinearCorrections : Prop :=
  ∀ {n k : ℕ} (U D : SmoothBoundedDomain (n+2)),
  closure (D.carrier : Set (Space (n+2)))⊆(U.carrier : Set (Space (n+2))) →
  ∀ (p : ℝ),1<p → ∀ (c : Space (n+2)→ℝ),ContDiff ℝ ∞ c →
  ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ) → 3+(n+2)/2≤k+2 →
  ∀ (M : ℝ),1+((n+2:ℕ):ℝ)/2<M →
  ∃ J : ℕ,M≤(J:ℝ) ∧
  ∃ d : SmoothProfileCoefficients (n+2) (profilePeriod p),
  ∃ Csharp epsilon : ℝ,0<Csharp ∧ 0<epsilon ∧ epsilon≤1 ∧
  (∀ tau : ℝ,0<tau → ∃ delta : ℝ,0<delta ∧ delta≤epsilon ∧
    ∀ h : ℝ,0<h → h≤delta → Csharp*h^(M-((n+2:ℕ):ℝ)/2)≤tau) ∧
  let ell := finiteAmplitudeFamily d.ell J
  let theta := finiteAmplitudeFamily d.theta J
  let W := finiteProfileFamily p d.corrector J
  ∀ h : ℝ,0<h → h≤epsilon →
  ∃ Phi : Space (n+2)≃ₜSpace (n+2),
  (∀ x,Phi x=correctedProfileCoordinates p h ell theta x) ∧
  ContDiff ℝ ∞ Phi ∧ ContDiff ℝ ∞ Phi.symm ∧
  ∃ r : Space (n+2)→ℝ,ContDiff ℝ 2 r ∧
  let u := correctedFiniteWave p h ell theta (profileFamilyAt W h) r
  let V : TopologicalSpace.Opens (Space (n+2)) :=
    ⟨Phi ⁻¹' (D.carrier : Set (Space (n+2))),D.carrier.isOpen.preimage Phi.continuous⟩
  ContDiffOn ℝ ∞ u (V : Set (Space (n+2))) ∧
  (∀ x∈V,0<‖_root_.gradient u x‖) ∧
  (∀ x∈V,(∑ i : Fin (n+2),coordinatePartial i
    (fun y => Real.exp (c y)*‖_root_.gradient u y‖^(p-2)*_root_.gradient u y i) x)=0) ∧
  (∀ phi : SmoothTest V,(∫ x,⟪
    (Real.exp (c x)*‖_root_.gradient u x‖^(p-2)) • _root_.gradient u x,
      _root_.gradient (phi : Space (n+2)→ℝ) x⟫_ℝ)=0) ∧
  (∀ y∈closure (D.carrier : Set (Space (n+2))),
    ‖relativeCorrectionGradient h r y‖≤Csharp*h^(M-((n+2:ℕ):ℝ)/2) ∧
    ‖(fderiv ℝ Phi (Phi.symm y)).adjoint (relativeCorrectionGradient h r y)‖≤
      Csharp*h^(M-((n+2:ℕ):ℝ)/2)) ∧
  ∀ y∈closure (D.carrier : Set (Space (n+2))),
    (Real.exp (y 0/h)/h)/8<‖_root_.gradient u (Phi.symm y)‖

end PalomarPaper
end
