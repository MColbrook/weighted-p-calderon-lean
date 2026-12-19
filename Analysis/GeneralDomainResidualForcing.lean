module
public import ClosedCoefficientSobolevLift

/-! Genuine Sobolev forcing families on the actual domain. A jointly smooth
scalar residual with ONE common compact support lifts smoothly into every
finite native Sobolev graph. ALL parameter jets are bounded by the actual
mixed spatial/parameter jets, with ONE constant before every family.
The closed spatial-jet evaluation proof adapts
OpenAICalderon Proof/Manuscript/MovingTrace/ResidualForcingJets.lean,
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause,
Copyright (c) 2026 Catalin I. Carstea and Lauri Oksanen.
The native general-domain forcing lift is constructed here from actual
PDEAtlas graph constraints; the fixed-ball forcing map is not assumed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open CalderonN CalderonN.BallDirichlet
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]
local instance (priority := 1500) domainForcingOperatorNorm
    (Ω : Set (Space n)) (q : ℕ) :
    NormedAddCommGroup (ClosedCoefficientJets n q →L[ℝ] WkpSpaceOn n q 2 Ω) :=
  ContinuousLinearMap.toNormedAddCommGroup

def domainSobolevForcingFamily
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) (f : P × Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Space n)) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → f (t,x)=0) : P → WkpSpaceOn n q 2 Ω :=
  fun t => closedCoefficientSobolevCLM Ω q
    (commonSupportClosedCoefficientFamily q f hf K hK hSupp t)

theorem domainSobolevForcingFamily_contDiff
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) (f : P × Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Space n)) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → f (t,x)=0) :
    ContDiff ℝ ∞ (domainSobolevForcingFamily Ω q f hf K hK hSupp) :=
  (closedCoefficientSobolevCLM Ω q).contDiff.comp
    (contDiff_commonSupportClosedCoefficientFamily q f hf K hK hSupp)

theorem domainSobolevForcingFamily_coordinate_ae
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) (f : P × Space n → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Space n)) (hK : IsCompact K)
    (hSupp : ∀ t x,x∉K → f (t,x)=0)
    (t : P) (d : DerivIndex n q) :
    (wkpCoordinateCLM d (domainSobolevForcingFamily Ω q f hf K hK hSupp t) :
      Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n Ω]
        PDE.iteratedPartialDeriv d.toList (fun x => f (t,x)) := by
  change (wkpCoordinateCLM d
    (closedCoefficientSobolevCLM Ω q
      (smoothCoefficientClosureInclusionL q
        (commonSupportCoefficientFamily q f hf K hK hSupp t))) :
          Space n → ℝ) =ᵐ[_] _
  rw [closedCoefficientSobolevCLM_smooth]
  have h := mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := q) (p := 2) (Ω := Ω)
    (coefficientValue q (commonSupportCoefficientFamily q f hf K hK hSupp t))
    (contDiff_coefficientValue q _) (hasCompactSupport_coefficientValue q _) d
  have he : coefficientValue q (commonSupportCoefficientFamily q f hf K hK hSupp t) =
      (fun x => f (t,x)) := by
    funext x
    exact coefficientValue_commonSupportCoefficientFamily q f hf K hK hSupp t x
  filter_upwards [h] with x hx
  exact hx.trans (congrFun (congrArg (PDE.iteratedPartialDeriv d.toList) he) x)

theorem domainSobolevForcingFamily_all_parameter_jets
    (Ω : Set (Space n)) [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)]
    (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : P × Space n → ℝ) (hf : ContDiff ℝ ∞ f)
        (K : Set (Space n)) (hK : IsCompact K)
        (hSupp : ∀ t x,x∉K → f (t,x)=0) (t : P) (N : ℕ) (M : ℝ),
        0 ≤ M →
        (∀ j≤N, ∀ l≤q, ∀ x,
          ‖iteratedFDeriv ℝ j
            (fun s : P => iteratedFDeriv ℝ l (fun z => f (s,z)) x) t‖ ≤ M) →
        ∀ j≤N,
          ‖iteratedFDeriv ℝ j
            (domainSobolevForcingFamily Ω q f hf K hK hSupp) t‖ ≤ C*M := by
  let L := closedCoefficientSobolevCLM Ω q
  refine ⟨‖L‖,norm_nonneg _,?_⟩
  intro f hf K hK hSupp t N M hM hResidual j hj
  let F := commonSupportClosedCoefficientFamily q f hf K hK hSupp
  have hF : ContDiff ℝ ∞ F :=
    contDiff_commonSupportClosedCoefficientFamily q f hf K hK hSupp
  have hFJet : ‖iteratedFDeriv ℝ j F t‖ ≤ M := by
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun v => ?_
    let B : ℝ := M * ∏ i, ‖v i‖
    have hB : 0 ≤ B := by dsimp [B]; positivity
    change ‖((iteratedFDeriv ℝ j F t) v).val‖ ≤ B
    refine (pi_norm_le_iff_of_nonneg hB).mpr fun l =>
      (BoundedContinuousFunction.norm_le hB).mpr fun x => ?_
    let eval := closedCoefficientJetEvaluationL q l x
    have he : eval ∘ F =
        (fun s : P => iteratedFDeriv ℝ l.val (fun z => f (s,z)) x) := by
      funext s
      simp only [F,Function.comp_apply,eval,closedCoefficientJetEvaluationL_apply,
        commonSupportClosedCoefficientFamily_val,commonSupportCoefficientFamily_jet]
    have hEval := eval.iteratedFDeriv_comp_left (x := t) hF.contDiffAt
      (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hBound : ‖(eval.compContinuousMultilinearMap (iteratedFDeriv ℝ j F t)) v‖ ≤ B := by
      rw [← hEval,he]
      have hl : l.val ≤ q := Nat.le_of_lt_succ l.isLt
      exact ((iteratedFDeriv ℝ j
        (fun s : P => iteratedFDeriv ℝ l.val (fun z => f (s,z)) x) t).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hResidual j hj l.val hl x)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply,eval,closedCoefficientJetEvaluationL_apply] using hBound
  change ‖iteratedFDeriv ℝ j (L ∘ F) t‖ ≤ _
  exact (L.norm_iteratedFDeriv_comp_left hF.contDiffAt
    (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans
      (mul_le_mul_of_nonneg_left hFJet (norm_nonneg _))

end WeightedCalderon.DistributionRegularity
