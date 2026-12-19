module
public import production_contract_full.OriginalMetricCommonCollarVocabulary
public import production_contract_full.FullCoupledGreenSourceVocabulary
public import production_contract_full.CoupledMetricKernelVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
public import production_contract_full.LocalGreenSingularityStatements
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import production_contract_full.SecondVariationStatements
/-! GENERAL common-collar comparison from ONE chosen original normal family
and its inward jets, with the given full rough preceding-type boundary form.
Geometry, full Hilbert inverses, all rough loads and SAME source/Green readings
are constructed outputs. No nonlinear solution or comparison certificate enters. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000

/- Canonical auxiliary proof cache for PalomarPaper.IsExteriorMetricIntegralLoad. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsCoupledExteriorHilbertSource._proof_1", "production_contract_full.CoupledExteriorHilbertVocabulary"), ("PalomarPaper.IsCoupledExteriorHilbertSource._proof_2", "production_contract_full.CoupledExteriorHilbertVocabulary"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_1", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_2", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.dilatedProductDistribution._proof_1", "production_contract_full.LocalGreenScalingVocabulary"), ("PalomarPaper.domainMeasure._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.domainMeasure._proof_2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.fluxDerivative._proof_6", "production_contract_full.MatrixKernelVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def IsExteriorMetricIntegralLoad {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1))) (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (d : CoupledExteriorData D p γ a B Ω S g)
    (Load : Lp ℝ 2 (metricVolumeMeasure (Ω : Set (Space (m+1))) g)→L[ℝ]
      StrongDual ℝ d.exteriorSpace.toSubmodule) : Prop :=
  ∀ F j,Integrable (fun x => F x*hkBase
      (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel j) x)
      (metricVolumeMeasure (Ω : Set (Space (m+1))) g) ∧
    Load F j=∫ x,F x*hkBase
      (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel j) x
      ∂metricVolumeMeasure (Ω : Set (Space (m+1))) g

/- Canonical auxiliary proof cache for PalomarPaper.NormalJetGreenComparisonProperties. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasFullWeightedBoundaryVariation._proof_1", "production_contract_full.SecondVariationStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_1", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_2", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_3", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HasNoncriticalHilbertReduction._proof_4", "production_contract_full.NoncriticalBoundaryReductionStatements"), ("PalomarPaper.HkAmbient._proof_1", "production_contract_full.SobolevVocabulary"), ("PalomarPaper.IsBoundedHkMap._proof_1", "production_contract_full.WeightedSourceVocabulary"), ("PalomarPaper.IsBoundedSymmetricBoundaryH12Form._proof_1", "production_contract_full.FractionalBoundaryVocabulary"), ("PalomarPaper.IsCoupledExteriorHilbertSource._proof_2", "production_contract_full.CoupledExteriorHilbertVocabulary"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_1", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.LocalGreenSingularityAndDilation._proof_2", "production_contract_full.LocalGreenSingularityStatements"), ("PalomarPaper.dilatedProductDistribution._proof_1", "production_contract_full.LocalGreenScalingVocabulary"), ("PalomarPaper.fluxDerivative._proof_6", "production_contract_full.MatrixKernelVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary"), ("PalomarPaper.secondJetLaplace._proof_1", "production_contract_full.LocalGreenGaugeVocabulary")]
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

def NormalJetGreenComparisonProperties {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (F : OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂)) : Prop :=
  ∃ c : OriginalMetricCommonCollar D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂) F,
    let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩
    let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩
    let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)))
    let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)))
    ∃ (d₁ : CoupledExteriorData D p γ₁ a₁ B O₁ S₁ F.model₁)
      (d₂ : CoupledExteriorData D p γ₂ a₂ B O₂ S₂ c.metric₂)
      (e : d₂.exteriorSpace.toSubmodule≃L[ℝ]d₁.exteriorSpace.toSubmodule),
      (∀ u,hkBase (outerJetReadout O₁ S₁ d₁.trace d₁.exteriorSpace d₁.full_kernel (e u))
        =ᵐ[domainMeasure O₁] fun x => hkBase
          (outerJetReadout O₂ S₂ d₂.trace d₂.exteriorSpace d₂.full_kernel u) (c.exterior x)) ∧
      (∀ ell,e (d₂.source (ell.comp e.toContinuousLinearMap)).1=(d₁.source ell).1) ∧
      ∃ (U : Lp ℝ 2 (metricVolumeMeasure c.exterior.target c.metric₂)≃ₗᵢ[ℝ]
          Lp ℝ 2 (metricVolumeMeasure c.exterior.source F.model₁))
        (Load₁ : Lp ℝ 2 (metricVolumeMeasure c.exterior.source F.model₁)→L[ℝ]
          StrongDual ℝ d₁.exteriorSpace.toSubmodule)
        (Load₂ : Lp ℝ 2 (metricVolumeMeasure c.exterior.target c.metric₂)→L[ℝ]
          StrongDual ℝ d₂.exteriorSpace.toSubmodule),
        (∀ f,(U f : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure c.exterior.source F.model₁]
          fun x => f (c.exterior x)) ∧
        (∀ f,(U.symm f : Space (m+1)→ℝ)=ᵐ[metricVolumeMeasure c.exterior.target c.metric₂]
          fun y => f (c.exterior.symm y)) ∧
        IsExteriorMetricIntegralLoad D p γ₁ a₁ B O₁ S₁ F.model₁ d₁ Load₁ ∧
        IsExteriorMetricIntegralLoad D p γ₂ a₂ B O₂ S₂ c.metric₂ d₂ Load₂ ∧
        (∀ f,(Load₁ (U f)).comp e.toContinuousLinearMap=Load₂ f) ∧
        (∀ f,e (d₂.source (Load₂ f)).1=(d₁.source (Load₁ (U f))).1) ∧
        ∃ (T₁ T₂ : Opens (Space (m+1))) (gJ₁ gJ₂ : MatrixField (m+1))
          (H₁ H₂ : Space (m+1)×Space (m+1)→ℝ),
          c.exterior.source∪frontier (D.carrier : Set (Space (m+1)))∪
            boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1))))⊆T₁ ∧
          c.exterior.target∪frontier (D.carrier : Set (Space (m+1)))∪
            boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1))))⊆T₂ ∧
          (T₁ : Set (Space (m+1)))⊆c.enlarged₁.carrier ∧
          (T₂ : Set (Space (m+1)))⊆c.enlarged₂.carrier ∧
          SmoothPositiveMatrix (T₁ : Set (Space (m+1))) gJ₁ ∧
          SmoothPositiveMatrix (T₂ : Set (Space (m+1))) gJ₂ ∧
          EqOn gJ₁ F.model₁ c.room₁ ∧ EqOn gJ₂ c.metric₂ c.room₂ ∧
          EqOn gJ₁ (linearizedMetric p γ₁ a₁)
            (boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1))))) ∧
          EqOn gJ₂ (linearizedMetric p γ₂ a₂)
            (boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1))))) ∧
          MatrixKernelProperties T₁ (metricConductivity gJ₁) H₁ (kernelDistribution T₁ H₁) ∧
          MatrixKernelProperties T₂ (metricConductivity gJ₂) H₂ (kernelDistribution T₂ H₂) ∧
          HasMetricBallDirichletComparison T₁ gJ₁ H₁ ∧
          HasMetricBallDirichletComparison T₂ gJ₂ H₂ ∧
          HasFullCoupledCompactGreenSources D c.enlarged₁ p γ₁ a₁ B O₁ S₁ F.model₁ d₁
            (T₁ : Set (Space (m+1))) gJ₁ H₁ ∧
          HasFullCoupledCompactGreenSources D c.enlarged₂ p γ₂ a₂ B O₂ S₂ c.metric₂ d₂
            (T₂ : Set (Space (m+1))) gJ₂ H₂ ∧
          ∀ x∈c.exterior.source,∀ y∈c.exterior.source,x≠y →
            H₁ (x,y)=H₂ (c.exterior x,c.exterior y)

/- Canonical auxiliary proof cache for PalomarPaper.NormalJetGreenComparison. -/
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

def NormalJetGreenComparison : Prop :=
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)),3 ≤ m+1 →
  ∀ p : ℝ,1<p → p≠2 →
  ∀ (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1)),
    SmoothPositiveWeight D.carrier γ₁ → SmoothPositiveWeight D.carrier γ₂ →
    ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))) →
    ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))) →
    (∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0) →
    (∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0) →
    ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))) →
    ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))) →
    ∀ B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
        (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
      IsWeightedBoundaryForm D p γ₁ a₁ (fun _ => 1) B →
      IsWeightedBoundaryForm D p γ₂ a₂ (fun _ => 1) B →
      ∀ F : OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂),
        OriginalFamilyNormalJetsMatch F →
        NormalJetGreenComparisonProperties D p γ₁ γ₂ a₁ a₂ B F
end PalomarPaper
end
