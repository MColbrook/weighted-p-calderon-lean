module
public import production_contract_full.VariationalBoundaryVocabulary
public import production_contract_full.WeightedSourceVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Complete expanded variation contracts. The boundary form acts on the full
rough H1/2 carrier. Energy limits use every Sobolev extension of each smooth
boundary direction, and affine minima use every genuine H1 extension. -/
@[expose] public noncomputable section
namespace PalomarPaper
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.HasFullWeightedBoundaryVariation. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.HasWeakGradient._proof_1", "production_contract_full.StatementVocabulary"), ("PalomarPaper.SameBoundaryDN._proof_1", "production_contract_full.BoundaryHolderVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def HasFullWeightedBoundaryVariation {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (p : ℝ) (γ f0 : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
      (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ) : Prop :=
  (∀ A : SmoothBoundaryAtlas D,IsBoundedSymmetricBoundaryH12Form D A B) ∧
  (∀ f,MemBoundaryH12 D f → 0 ≤ B f f) ∧
  ∀ K : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
    (∀ (H : Space (m+1) → ℝ) (hH : Space (m+1) → Space (m+1)),
      MemW1p D.carrier p H hH →
      SameTrace D.carrier p H K.toFun hH (gradient K.toFun) →
      Tendsto (reducedEnergyQuotient D.carrier p γ f0 (gradient f0) H hH)
        (𝓝[≠] 0) (𝓝 (B (fun x => K x.val) (fun x => K x.val)))) ∧
    ∃ r : Lp (Space (m+1)) 2 (domainMeasure D.carrier),
      IsWeightedAffineMinimizer D.carrier p γ a (gradient K.toFun) r ∧
      B (fun x => K x.val) (fun x => K x.val)=‖r‖^2 ∧
      B (fun x => K x.val) (fun x => K x.val)=
        weightedBoundaryCost D.carrier p γ a (gradient K.toFun) ∧
      ∀ U : Hk (m+1) 1 (D.carrier : Set (Space (m+1))),
        SameTrace D.carrier 2 (hkBase U) K.toFun (h1Gradient U) (gradient K.toFun) →
        IsWeightedAffineMinimizer D.carrier p γ a (h1Gradient U) r ∧
        ∀ L : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
          ∀ V : Hk (m+1) 1 (D.carrier : Set (Space (m+1))),
            SameTrace D.carrier 2 (hkBase V) L.toFun (h1Gradient V) (gradient L.toFun) →
            Integrable (fun x => ⟪r x,linearizedSqrtAction p (γ x) (a x)
              (h1Gradient V x)⟫_ℝ) (domainMeasure D.carrier) ∧
            B (fun x => K x.val) (fun x => L x.val)=
              ∫ x,⟪r x,linearizedSqrtAction p (γ x) (a x)
                (h1Gradient V x)⟫_ℝ ∂domainMeasure D.carrier

def SuperquadraticSecondVariation : Prop :=
  ∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (_hn : 2 ≤ m+1)
    (p : ℝ) (_hp : 2 < p) (γ : Space (m+1) → ℝ)
    (_hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (_hf0 : ContDiff ℝ ∞ f0)
    (u : Space (m+1) → ℝ) (a0 : Space (m+1) → Space (m+1)),
    IsWeakSolution D.carrier p γ u a0 →
    SameTrace D.carrier p u f0 a0 (gradient f0) →
    ∃ w : Space (m+1) → ℝ,
      ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      IsWeakSolution D.carrier p γ w (gradient w) ∧
      EqOn w f0 (frontier (D.carrier : Set (Space (m+1)))) ∧
      w=ᵐ[domainMeasure D.carrier]u ∧
      gradient w=ᵐ[domainMeasure D.carrier]a0 ∧
      ContDiffOn ℝ ∞ w
        (closure (D.carrier : Set (Space (m+1)))∩{x | gradient w x≠0}) ∧
      ∃ B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
        (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ,
        HasFullWeightedBoundaryVariation D p γ f0 (gradient w) B
end PalomarPaper
end
