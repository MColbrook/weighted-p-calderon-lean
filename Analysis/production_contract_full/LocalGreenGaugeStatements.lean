module
public import production_contract_full.LocalGreenScalingVocabulary
public import Lean.Meta.Tactic.AuxLemma
public import Lean.Util.CollectAxioms
/-! Pure full statements for manuscript local Green jets/continuation and paired
Green coordinates. Hypotheses retain actual LF distribution laws and original
smooth graph geometry; no pole/frame/inverse/potential certificate is input.
Codex AI. Source proofs reuse attributed pinned native proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace Metric
open scoped ContDiff Distributions Topology
set_option autoImplicit false

/- Canonical auxiliary proof cache for PalomarPaper.LocalGreenSecondJets. -/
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

def LocalGreenSecondJets : Prop :=
  ∀ {m : ℕ}
(hn : 2 ≤ m+1)
    (S : Opens (Space (m+1))) (g : MatrixField (m+1)) (hg : SmoothPositiveMatrix (S : Set (Space (m+1))) g)
    (T : 𝓓'(productDomain S,ℝ)) (G : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData : MetricGreenData S g G T)
    (hConn : IsConnected (S : Set (Space (m+1))))
    (cOuter cInner : (Space (m+1))) (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hInner : closure (Metric.ball cInner r) ⊆ Metric.ball cOuter R)
    (hOuter : closure (Metric.ball cOuter R) ⊆ (S : Set (Space (m+1))))
    (P : (Space (m+1))) (hP : P ∈ Metric.ball cInner r)
    {U : Set (Space (m+1))} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUInner : U ⊆ Metric.ball cInner r) (hSep : P ∉ closure U),
    let jet : U → ScalarSecondJet (m+1) := greenPoleSecondJet G P
    Submodule.span ℝ (range jet) = (-secondJetLaplace g P).ker ∧
      (∀ (c : ℝ) (b : Fin (m+1) → ℝ),
        ∃ v ∈ Submodule.span ℝ (range jet),v.1 = c ∧ v.2.1 = b) ∧
      ∃ (k : ℕ) (z : Fin k → U),Function.Injective z ∧
        LinearIndependent ℝ (fun i => jet (z i)) ∧
        Submodule.span ℝ (range (fun i => jet (z i))) =
          (-secondJetLaplace g P).ker


/- Canonical auxiliary proof cache for PalomarPaper.LocalMetricContinuation. -/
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

def LocalMetricContinuation : Prop :=
  ∀ {m : ℕ}
(hn : 3 ≤ m+1)
    (S : Opens (Space (m+1))) (g₁ : MatrixField (m+1)) (hg₁ : SmoothPositiveMatrix (S : Set (Space (m+1))) g₁)
    (T₁ : 𝓓'(productDomain S,ℝ)) (G₁ : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData₁ : MetricGreenData S g₁ G₁ T₁)
    (g₂ : MatrixField (m+1)) (hg₂ : SmoothPositiveMatrix (S : Set (Space (m+1))) g₂)
    (T₂ : 𝓓'(productDomain S,ℝ)) (G₂ : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData₂ : MetricGreenData S g₂ G₂ T₂)
    {W : Set (Space (m+1))} (hW : IsOpen W) (hWS : W ⊆ (S : Set (Space (m+1))))
    {N : Set (Space (m+1))} (hN : IsOpen N) (h0N : (0 : (Space (m+1))) ∈ N) (hNS : N ⊆ (S : Set (Space (m+1))))
    {Q : Set (Space m)} (hQ : IsOpen Q) (h0Q : (0 : Space m) ∈ Q)
    (q : Space m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    (hCoord₁ : HarmonicCoordinates (S : Set (Space (m+1))) g₁)
    (hCoord₂ : HarmonicCoordinates (S : Set (Space (m+1))) g₂)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (offDiagonal W)),
    ∃ r > 0, ball (0 : (Space (m+1))) r ⊆ (S : Set (Space (m+1))) ∧ EqOn g₁ g₂ (ball 0 r)


/- Canonical auxiliary proof cache for PalomarPaper.PairedGreenHessians. -/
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

def PairedGreenHessians : Prop :=
  ∀ {m : ℕ}
(hn : 3 ≤ m+1)
    (S : Opens (Space (m+1))) (g₁ : MatrixField (m+1)) (hg₁ : SmoothPositiveMatrix (S : Set (Space (m+1))) g₁)
    (T₁ : 𝓓'(productDomain S,ℝ)) (G₁ : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData₁ : MetricGreenData S g₁ G₁ T₁)
    (g₂ : MatrixField (m+1)) (hg₂ : SmoothPositiveMatrix (S : Set (Space (m+1))) g₂)
    (T₂ : 𝓓'(productDomain S,ℝ)) (G₂ : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData₂ : MetricGreenData S g₂ G₂ T₂)
    {W : Set (Space (m+1))} (hW : IsOpen W) (hWS : W ⊆ (S : Set (Space (m+1))))
    {N : Set (Space (m+1))} (hN : IsOpen N) (h0N : (0 : (Space (m+1))) ∈ N) (hNS : N ⊆ (S : Set (Space (m+1))))
    {Q : Set (Space m)} (hQ : IsOpen Q) (h0Q : (0 : Space m) ∈ Q)
    (q : Space m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    (hCoord₁ : HarmonicCoordinates (S : Set (Space (m+1))) g₁)
    (hCoord₂ : HarmonicCoordinates (S : Set (Space (m+1))) g₂)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (offDiagonal W)),
    ∃ (q : (Space (m+1))) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : (Space (m+1))) ∉ closedBall q r ∧
    ∃ (k : ℕ) (a : Fin k → ball q r) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ)) (V : Set (Space (m+1))),
      IsOpen V ∧ (0 : (Space (m+1))) ∈ V ∧ Function.Injective a ∧ V ⊆ (S : Set (Space (m+1))) ∧
      (∀ x ∈ V,∀ i,x ≠ (a i : (Space (m+1)))) ∧
      (∀ i,Harmonic V g₁
        (greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i))) ∧
      (∀ i,Harmonic V g₂
        (greenFiniteCombination (fun j x => G₂ (x,(a j : (Space (m+1))))) (b i))) ∧
      (∀ i,EqOn
        (greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i))
        (greenFiniteCombination (fun j x => G₂ (x,(a j : (Space (m+1))))) (b i)) (W ∩ V)) ∧
      LinearIndependent ℝ (fun i => coordinateHessian
        (greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i)) 0) ∧
      (∀ H : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        H ∈ Submodule.span ℝ (range fun i => coordinateHessian
          (greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i)) 0) ↔
          H.transpose = H ∧ ((g₁ 0)⁻¹ * H).trace = 0) ∧
      (∀ i,
        greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i) 0 =
          greenFiniteCombination (fun j x => G₂ (x,(a j : (Space (m+1))))) (b i) 0 ∧
        fderiv ℝ (greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i)) 0 =
          fderiv ℝ (greenFiniteCombination (fun j x => G₂ (x,(a j : (Space (m+1))))) (b i)) 0 ∧
        coordinateHessian (greenFiniteCombination (fun j x => G₁ (x,(a j : (Space (m+1))))) (b i)) 0 =
          coordinateHessian (greenFiniteCombination (fun j x => G₂ (x,(a j : (Space (m+1))))) (b i)) 0)


/- Canonical auxiliary proof cache for PalomarPaper.PairedGreenCoordinates. -/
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

def PairedGreenCoordinates : Prop :=
  ∀ {m : ℕ}
(hn : 3 ≤ m+1)
    (S : Opens (Space (m+1))) (g₁ : MatrixField (m+1)) (hg₁ : SmoothPositiveMatrix (S : Set (Space (m+1))) g₁)
    (T₁ : 𝓓'(productDomain S,ℝ)) (G₁ : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData₁ : MetricGreenData S g₁ G₁ T₁)
    (g₂ : MatrixField (m+1)) (hg₂ : SmoothPositiveMatrix (S : Set (Space (m+1))) g₂)
    (T₂ : 𝓓'(productDomain S,ℝ)) (G₂ : (Space (m+1)) × (Space (m+1))→ℝ)
    (hData₂ : MetricGreenData S g₂ G₂ T₂)
    {W : Set (Space (m+1))} (hW : IsOpen W) (hWS : W ⊆ (S : Set (Space (m+1))))
    {N : Set (Space (m+1))} (hN : IsOpen N) (h0N : (0 : (Space (m+1))) ∈ N) (hNS : N ⊆ (S : Set (Space (m+1))))
    {Q : Set (Space m)} (hQ : IsOpen Q) (h0Q : (0 : Space m) ∈ Q)
    (q : Space m → ℝ) (hq : ContDiffOn ℝ ∞ q Q)
    (hq0 : q 0 = 0) (hDq0 : fderiv ℝ q 0 = 0)
    (hKnown : {x ∈ N | x (Fin.last m) < q (graphHorizontalProjection m x)} ⊆ W)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (offDiagonal W)),
    ∃ (q : (Space (m+1))) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : (Space (m+1))) ∉ closedBall q r ∧
    ∃ (k : ℕ) (a : Fin k → ball q r)
      (c : Fin (m+1) → (Fin k → ℝ)) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ))
      (e₁ e₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))),
      (Function.Injective a ∧ (0 : (Space (m+1))) ∈ e₁.source ∧ (0 : (Space (m+1))) ∈ e₂.source ∧
      e₁.source ⊆ (S : Set (Space (m+1))) ∧ e₂.source ⊆ (S : Set (Space (m+1))) ∧
      (∀ x ∈ e₁.source,∀ i,x ≠ (a i : (Space (m+1)))) ∧
      (∀ x ∈ e₂.source,∀ i,x ≠ (a i : (Space (m+1)))) ∧
      e₁.target = e₂.target ∧ e₁ (0 : (Space (m+1))) = e₂ (0 : (Space (m+1))) ∧
      (∀ x ∈ e₁.source,∀ i,e₁ x i =
        greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) (c i) x) ∧
      (∀ x ∈ e₂.source,∀ i,e₂ x i =
        greenFiniteCombination (fun j y => G₂ (y,(a j : (Space (m+1))))) (c i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      SmoothPositiveMatrix e₁.target (pullbackMetric g₁ e₁.symm) ∧
      SmoothPositiveMatrix e₂.target (pullbackMetric g₂ e₂.symm) ∧
      HarmonicCoordinates e₁.target (pullbackMetric g₁ e₁.symm) ∧
      HarmonicCoordinates e₂.target (pullbackMetric g₂ e₂.symm) ∧
      (∀ d : Fin k → ℝ,Harmonic e₁.target
        (pullbackMetric g₁ e₁.symm)
        (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) d ∘ e₁.symm)) ∧
      (∀ d : Fin k → ℝ,Harmonic e₂.target
        (pullbackMetric g₂ e₂.symm)
        (greenFiniteCombination (fun j y => G₂ (y,(a j : (Space (m+1))))) d ∘ e₂.symm)) ∧
      LinearIndependent ℝ (fun i => coordinateHessian
        (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) (b i) ∘ e₁.symm) (e₁ (0 : (Space (m+1))))) ∧
      (∀ H : Matrix (Fin (m+1)) (Fin (m+1)) ℝ,
        H ∈ Submodule.span ℝ (range fun i => coordinateHessian
          (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) (b i) ∘ e₁.symm) (e₁ (0 : (Space (m+1))))) ↔
          H.transpose = H ∧ (((pullbackMetric g₁ e₁.symm) (e₁ (0 : (Space (m+1)))))⁻¹ * H).trace = 0) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen O ∧ O ⊆ e₁.target ∩ e₂.target ∧ e₁ (0 : (Space (m+1))) ∈ closure O ∧
       EqOn e₁.symm e₂.symm O ∧
       ∀ d : Fin k → ℝ,EqOn
         (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) d ∘ e₁.symm)
         (greenFiniteCombination (fun j y => G₂ (y,(a j : (Space (m+1))))) d ∘ e₂.symm) O)) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       EqOn (pullbackMetric g₁ e₁.symm) (pullbackMetric g₂ e₂.symm) O ∧
       EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
         (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (offDiagonal O)) ∧
      (∀ d : Fin k → ℝ,
        (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) d ∘ e₁.symm) (e₁ (0 : (Space (m+1)))) =
          (greenFiniteCombination (fun j y => G₂ (y,(a j : (Space (m+1))))) d ∘ e₂.symm) (e₁ (0 : (Space (m+1)))) ∧
        fderiv ℝ (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) d ∘ e₁.symm) (e₁ (0 : (Space (m+1)))) =
          fderiv ℝ (greenFiniteCombination (fun j y => G₂ (y,(a j : (Space (m+1))))) d ∘ e₂.symm) (e₁ (0 : (Space (m+1)))) ∧
        coordinateHessian (greenFiniteCombination (fun j y => G₁ (y,(a j : (Space (m+1))))) d ∘ e₁.symm) (e₁ (0 : (Space (m+1)))) =
          coordinateHessian (greenFiniteCombination (fun j y => G₂ (y,(a j : (Space (m+1))))) d ∘ e₂.symm) (e₁ (0 : (Space (m+1)))))

end PalomarPaper
end
