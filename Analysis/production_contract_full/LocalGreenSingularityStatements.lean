module
public import production_contract_full.LocalGreenGaugeStatements
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Full pure local Green singularity, entire-product smooth difference,
two-variable LF dilation and all standard joint derivative bounds.
Codex AI; statement preserves the accepted source hypotheses. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace Metric Filter
open scoped ContDiff Distributions Topology
set_option autoImplicit false
/- Canonical auxiliary proof cache for PalomarPaper.LocalGreenSingularityAndDilation. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let permitted := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let entries : List (String × String) := [("PalomarPaper.MetricGreenData._proof_1", "production_contract_full.LocalGreenGaugeVocabulary"), ("PalomarPaper.MetricGreenData._proof_2", "production_contract_full.LocalGreenGaugeVocabulary"), ("PalomarPaper.MetricGreenData._proof_3", "production_contract_full.LocalGreenGaugeVocabulary"), ("PalomarPaper.MetricGreenData._proof_4", "production_contract_full.LocalGreenGaugeVocabulary"), ("PalomarPaper.numeralAtLeastTwo2", "production_contract_full.StatementVocabulary")]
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

def LocalGreenSingularityAndDilation : Prop :=
  ∀ {m : ℕ}
(hn : 2 ≤ m+1)
    (S : Opens (Space (m+1))) (g : MatrixField (m+1)) (hg : SmoothPositiveMatrix (S : Set (Space (m+1))) g)
    (T : 𝓓'(productDomain S,ℝ)) (G : (Space (m+1))×(Space (m+1))→ℝ)
    (hData : MetricGreenData S g G T)
    (h0 : (0 : (Space (m+1))) ∈ (S : Set (Space (m+1))))
    (B : Opens (Space (m+1))) (hBc : IsCompact (closure (B : Set (Space (m+1)))))
    (hBSclos : closure (B : Set (Space (m+1))) ⊆ (S : Set (Space (m+1))))
    (TB : 𝓓'(productDomain B,ℝ)) (GB : (Space (m+1))×(Space (m+1))→ℝ)
    (hDataB : MetricGreenData B g GB TB)
    (V : Opens (Space (m+1))) (hVc : IsCompact (closure (V : Set (Space (m+1)))))
    (hVBclos : closure (V : Set (Space (m+1))) ⊆ (B : Set (Space (m+1)))),
    (
    (∃ H : (Space (m+1)) × (Space (m+1)) → ℝ,ContDiffOn ℝ ∞ H ((V : Set (Space (m+1))) ×ˢ (V : Set (Space (m+1)))) ∧
      EqOn (fun p : (Space (m+1)) × (Space (m+1)) => G p-GB p) H (offDiagonal (V : Set (Space (m+1)))) ∧
      T.comp (TestFunction.monoCLM ℝ :
        𝓓(productDomain V,ℝ) →L[ℝ] 𝓓(productDomain S,ℝ)) -
      TB.comp (TestFunction.monoCLM ℝ :
        𝓓(productDomain V,ℝ) →L[ℝ] 𝓓(productDomain B,ℝ)) =
      Distribution.ofFun (productDomain V)
        (fun p : (Space (m+1)) × (Space (m+1)) => metricDensity g p.1*H p*metricDensity g p.2)
        (volume.restrict (productDomain V : Set ((Space (m+1)) × (Space (m+1))))) ⊤) ∧
    (∃ rho > 0,closedBall (0 : (Space (m+1))) rho ⊆ (S : Set (Space (m+1))) ∧
      ((m+1=2) → ∃ C0 : ℝ,0 ≤ C0 ∧
        ∀ x ∈ closedBall (0 : (Space (m+1))) rho,∀ y ∈ closedBall (0 : (Space (m+1))) rho,x ≠ y →
          |G (x,y)+(2*Real.pi)⁻¹*Real.log (dist x y)| ≤ C0) ∧
      ((3 ≤ m+1) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall (0 : (Space (m+1))) rho,∀ q∈closedBall (0 : (Space (m+1))) rho,x≠q →
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2 : ℕ) : ℝ)*unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q) ∧
      ∀ j : ℕ,∃ C : ℝ,0 ≤ C ∧
        (((m+1)=2) → ∀ x ∈ closedBall (0 : (Space (m+1))) rho,
          ∀ y ∈ closedBall (0 : (Space (m+1))) rho,x ≠ y →
            ∀ k : ℕ,0 < k → k ≤ j → ‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C/dist x y^k) ∧
        ((3 ≤ m+1) → ∀ x ∈ closedBall (0 : (Space (m+1))) rho,
          ∀ y ∈ closedBall (0 : (Space (m+1))) rho,x ≠ y →
            ∀ k ≤ j,‖iteratedFDeriv ℝ k G (x,y)‖ ≤ C/dist x y^(((m+1)-2)+k))) ∧
    (∀ (lam : ℝ) (hlam : 0 < lam),
        let Sd := dilatedDomain S lam
        let gd := dilatedMetric g lam
        let Td := dilatedProductDistribution S T lam
        let Gd := dilatedKernel G lam
        ContDiffOn ℝ ∞ Gd (offDiagonal (Sd : Set (Space (m+1)))) ∧
        (∀ psi : 𝓓(productDomain Sd,ℝ),
          Td psi = Td (productTestSwap Sd psi)) ∧
        (∀ psi : 𝓓(productDomain Sd,ℝ),
          Td (firstMetricNegativeTest Sd gd psi) =
            ∫ x,psi (x,x)*metricDensity gd x ∂volume.restrict (Sd : Set (Space (m+1)))) ∧
        (∀ psi : 𝓓(productDomain Sd,ℝ),
          Td (secondMetricNegativeTest Sd gd psi) =
            ∫ x,psi (x,x)*metricDensity gd x ∂volume.restrict (Sd : Set (Space (m+1)))) ∧
        Td.comp (TestFunction.monoCLM ℝ :
          𝓓(offDiagonalDomain Sd,ℝ) →L[ℝ] 𝓓(productDomain Sd,ℝ)) =
          Distribution.ofFun (offDiagonalDomain Sd)
            (fun p : (Space (m+1)) × (Space (m+1)) => metricDensity gd p.1*Gd p*metricDensity gd p.2)
            (volume.restrict (offDiagonalDomain Sd : Set ((Space (m+1)) × (Space (m+1))))) ⊤) ∧
    (3 ≤ m+1 → ∀ (D : Set ((Space (m+1)) × (Space (m+1)))),Bornology.IsBounded D →
      ∀ (delta : ℝ),0 < delta → (∀ p ∈ D,delta ≤ dist p.1 p.2) →
        ∀ j : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ᶠ lam in nhds (0 : ℝ),0 < lam →
          D⊆offDiagonal (dilatedDomain S lam : Set (Space (m+1))) ∧
          ContDiffOn ℝ ∞ (dilatedKernel G lam) D ∧
          ∀ p ∈ D,∀ k ≤ j,‖iteratedFDeriv ℝ k (dilatedKernel G lam) p‖ ≤ C)
    ) ∧
    ∀ a∈(S : Set (Space (m+1))),
    ∃ rho>0,closedBall a rho⊆(S : Set (Space (m+1))) ∧
      ((m+1=2) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          |G (x,q)+(2*Real.pi)⁻¹*Real.log (dist x q)|≤C0) ∧
      ((3≤ m+1) → ∃ C0 : ℝ,0≤C0 ∧
        ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2 : ℕ) : ℝ)*unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q) ∧
      ∀ j : ℕ,∃ C : ℝ,0≤C ∧
        ((m+1=2) → ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          ∀ k : ℕ,0<k → k≤j → ‖iteratedFDeriv ℝ k G (x,q)‖≤C/dist x q^k) ∧
        ((3≤ m+1) → ∀ x∈closedBall a rho,∀ q∈closedBall a rho,x≠q →
          ∀ k≤j,‖iteratedFDeriv ℝ k G (x,q)‖≤C/dist x q^(((m+1)-2)+k))
end PalomarPaper
end
