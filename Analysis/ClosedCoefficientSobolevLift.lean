module
public import MatrixClassicalBoundaryResidual
public import Proof.CalderonN.CommonSupportMultiplierDerivative
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Genuine bounded finite Sobolev forcing lifts on the actual domain from
the closed space of actual spatial jets. Smooth compact coefficients give
the real weak-derivative graph; continuity and the closed graph constraints
then extend this map to its genuine jet completion. This lets the already
proved common-support smooth parameter-family theorem feed the actual
general-domain Poisson inverse. No Sobolev graph or parameter-jet certificate
is assumed. Codex AI; attributed OpenAICalderon
closed coefficient jets/common-support calculus, PDEAtlas genuine graph
constructors/closedness and Mathlib bounded-continuous Lp CLMs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open CalderonN CalderonN.BallDirichlet
open scoped ContDiff Sobolev ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

def actualMultilinearPointCLM {k : ℕ} (v : Fin k → Space n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ => F v
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ →ₗ[ℝ] ℝ).mkContinuous
    (∏ j, ‖v j‖) (fun F => by
      change ‖F v‖ ≤ (∏ j, ‖v j‖) * ‖F‖
      simpa only [mul_comm] using F.le_opNorm v)

def coefficientJetWordReadoutCLM
    (q : ℕ) (b : List (Fin n)) (hb : b.length ≤ q) :
    CoefficientJetSpace n q →L[ℝ] (Space n →ᵇ ℝ) :=
  (ContinuousLinearMap.compLeftContinuousBounded (Space n)
    (actualMultilinearPointCLM (fun j => EuclideanSpace.single (b.get j) (1 : ℝ)))).comp
      (ContinuousLinearMap.proj (⟨b.length,Nat.lt_succ_of_le hb⟩ : Fin (q+1)))

private theorem actual_directionalWord_map_single
    (b : List (Fin n)) (f : Space n → ℝ) :
    directionalWord (b.map (fun i => EuclideanSpace.single i (1 : ℝ))) f =
      PDE.iteratedPartialDeriv b f := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    simp only [List.map_cons,directionalWord,PDE.iteratedPartialDeriv,ih]
    rfl

theorem coefficientJetWordReadoutCLM_smooth
    (q : ℕ) (b : List (Fin n)) (hb : b.length ≤ q)
    (F : SmoothCoefficientJets n q) (x : Space n) :
    coefficientJetWordReadoutCLM q b hb F.val x =
      PDE.iteratedPartialDeriv b (coefficientValue q F) x := by
  change (F.val ⟨b.length,Nat.lt_succ_of_le hb⟩ x)
    (fun j => EuclideanSpace.single (b.get j) (1 : ℝ)) = _
  rw [coefficientJet_eq_iteratedFDeriv]
  rw [← directionalWord_ofFn_eq_iteratedFDeriv (contDiff_coefficientValue q F)]
  change directionalWord (List.ofFn
    ((fun i => EuclideanSpace.single i (1 : ℝ)) ∘ b.get)) (coefficientValue q F) x = _
  rw [← List.map_ofFn,List.ofFn_get,actual_directionalWord_map_single]

def coefficientJetsSobolevAmbientCLM
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) : CoefficientJetSpace n q →L[ℝ] WkpAmbientOn n q 2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : DerivIndex n q => DerivLp n 2 Ω)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun d : DerivIndex n q =>
        (BoundedContinuousFunction.toLp 2 (SobolevSpace.domainMeasure n Ω) ℝ).comp
          (coefficientJetWordReadoutCLM q d.toList d.toList_length_le)))

theorem coefficientJetsSobolevAmbientCLM_smooth
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) (F : SmoothCoefficientJets n q) :
    coefficientJetsSobolevAmbientCLM Ω q F.val =
      (mkWkpSpaceOnOfContDiff (n := n) (k := q) (p := 2) (Ω := Ω)
        (coefficientValue q F) (contDiff_coefficientValue q F)
        (hasCompactSupport_coefficientValue q F) : WkpAmbientOn n q 2 Ω) := by
  apply PiLp.ext
  intro d
  apply Lp.ext
  have hread := BoundedContinuousFunction.coeFn_toLp
    (p := 2) (μ := SobolevSpace.domainMeasure n Ω) (𝕜 := ℝ)
      (coefficientJetWordReadoutCLM q d.toList d.toList_length_le F.val)
  have hgraph := mkWkpSpaceOnOfContDiff_apply_ae
    (n := n) (k := q) (p := 2) (Ω := Ω) (coefficientValue q F)
    (contDiff_coefficientValue q F) (hasCompactSupport_coefficientValue q F) d
  filter_upwards [hread,hgraph] with x hx hy
  change (BoundedContinuousFunction.toLp 2 (SobolevSpace.domainMeasure n Ω) ℝ
    (coefficientJetWordReadoutCLM q d.toList d.toList_length_le F.val)) x = _
  exact hx.trans ((coefficientJetWordReadoutCLM_smooth
    q d.toList d.toList_length_le F x).trans hy.symm)

theorem coefficientJetsSobolevAmbientCLM_closed_mem
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) (F : ClosedCoefficientJets n q) :
    coefficientJetsSobolevAmbientCLM Ω q F.val ∈ wkpSubmoduleOn n q 2 Ω := by
  have hs : (smoothCoefficientJetSubmodule n q : Set (CoefficientJetSpace n q)) ⊆
      {J | coefficientJetsSobolevAmbientCLM Ω q J ∈ wkpSubmoduleOn n q 2 Ω} := by
    intro J hJ
    change coefficientJetsSobolevAmbientCLM Ω q J ∈ wkpSubmoduleOn n q 2 Ω
    rw [coefficientJetsSobolevAmbientCLM_smooth Ω q ⟨J,hJ⟩]
    exact (mkWkpSpaceOnOfContDiff (n := n) (k := q) (p := 2) (Ω := Ω)
      (coefficientValue q ⟨J,hJ⟩) (contDiff_coefficientValue q ⟨J,hJ⟩)
      (hasCompactSupport_coefficientValue q ⟨J,hJ⟩)).property
  have hc : IsClosed
      {J | coefficientJetsSobolevAmbientCLM Ω q J ∈ wkpSubmoduleOn n q 2 Ω} :=
    (isClosed_WkpSubmoduleOn n q 2 Ω).preimage
      (coefficientJetsSobolevAmbientCLM Ω q).continuous
  have hF : F.val ∈ closure
      (smoothCoefficientJetSubmodule n q : Set (CoefficientJetSpace n q)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact F.property
  exact closure_minimal hs hc hF

def closedCoefficientSobolevCLM
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) : ClosedCoefficientJets n q →L[ℝ] WkpSpaceOn n q 2 Ω :=
  ((coefficientJetsSobolevAmbientCLM Ω q).comp
    (smoothCoefficientJetSubmodule n q).topologicalClosure.subtypeL).codRestrict
      (wkpSubmoduleOn n q 2 Ω) (coefficientJetsSobolevAmbientCLM_closed_mem Ω q)

theorem closedCoefficientSobolevCLM_smooth
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) (F : SmoothCoefficientJets n q) :
    closedCoefficientSobolevCLM Ω q (smoothCoefficientClosureInclusionL q F) =
      mkWkpSpaceOnOfContDiff (n := n) (k := q) (p := 2) (Ω := Ω)
        (coefficientValue q F) (contDiff_coefficientValue q F)
        (hasCompactSupport_coefficientValue q F) := by
  apply Subtype.ext
  exact coefficientJetsSobolevAmbientCLM_smooth Ω q F

end WeightedCalderon.DistributionRegularity
