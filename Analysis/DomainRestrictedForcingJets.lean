module
public import GeneralDomainResidualForcing

/-! Native Sobolev forcing jet estimates using ONLY the actual domain.
True boundary layers grow in the exterior, so a bound on all ambient points
would be inapplicable. Coordinatewise actual L2 bounds on the real domain
control the genuine Sobolev graph norm and every parameter derivative.
Global joint smoothness/common support is used for differentiation, not for
the size estimate. Codex AI; attributed native graph,
closed coefficient calculus and Mathlib Lp/PiLp linear maps are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open CalderonN CalderonN.BallDirichlet
open scoped ContDiff Sobolev ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

theorem closedCoefficientSobolevCLM_norm_le_of_domain_jets
    (Ω : Set (Space n)) (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)] (q : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (J : ClosedCoefficientJets n q) (B : ℝ),0 ≤ B →
      (∀ l : Fin (q+1),∀ x∈Ω,‖J.val l x‖ ≤ B) →
      ‖closedCoefficientSobolevCLM Ω q J‖ ≤ C*B := by
  let μ := SobolevSpace.domainMeasure n Ω
  let mass : ℝ := (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)
  let E := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : DerivIndex n q => DerivLp n 2 Ω)).symm.toContinuousLinearMap
  refine ⟨‖E‖*mass,mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
    (NNReal.coe_nonneg _) _),?_⟩
  intro J B hB hJets
  let U := coefficientJetsSobolevAmbientCLM Ω q J.val
  have hCoord (d : DerivIndex n q) : ‖U d‖ ≤ mass*B := by
    let b := coefficientJetWordReadoutCLM q d.toList d.toList_length_le J.val
    change ‖BoundedContinuousFunction.toLp 2 μ ℝ b‖ ≤ mass*B
    apply Lp.norm_le_of_ae_bound hB
    filter_upwards [BoundedContinuousFunction.coeFn_toLp
      (p := 2) (μ := μ) (𝕜 := ℝ) b,
      ae_restrict_mem hΩ] with x hx hxΩ
    rw [hx]
    change ‖(J.val ⟨d.toList.length,Nat.lt_succ_of_le d.toList_length_le⟩ x)
      (fun j => EuclideanSpace.single (d.toList.get j) (1 : ℝ))‖ ≤ B
    have h := (J.val ⟨d.toList.length,Nat.lt_succ_of_le d.toList_length_le⟩ x).le_opNorm
      (fun j => EuclideanSpace.single (d.toList.get j) (1 : ℝ))
    have hUnits : (∏ j : Fin d.toList.length,
        ‖EuclideanSpace.single (d.toList.get j) (1 : ℝ)‖)=1 := by simp
    rw [hUnits,mul_one] at h
    exact h.trans (hJets _ x hxΩ)
  have hPi : ‖fun d : DerivIndex n q => U d‖ ≤ mass*B :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (NNReal.coe_nonneg _) _) hB)).mpr hCoord
  have hE : E (fun d : DerivIndex n q => U d)=U := by
    apply PiLp.ext
    intro d
    rfl
  change ‖U‖ ≤ _
  rw [←hE]
  calc
    ‖E (fun d : DerivIndex n q => U d)‖ ≤ ‖E‖ * ‖fun d : DerivIndex n q => U d‖ :=
      E.le_opNorm _
    _ ≤ ‖E‖*(mass*B) := mul_le_mul_of_nonneg_left hPi (norm_nonneg _)
    _ = (‖E‖*mass)*B := by ring

theorem domainSobolevForcingFamily_all_parameter_jets_on_domain
    (Ω : Set (Space n)) (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (SobolevSpace.domainMeasure n Ω)] (q : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧
      ∀ (f : P × Space n → ℝ) (hf : ContDiff ℝ ∞ f)
        (K : Set (Space n)) (hK : IsCompact K)
        (hSupp : ∀ t x,x∉K → f (t,x)=0) (t : P) (N : ℕ) (M : ℝ),
        0 ≤ M →
        (∀ j≤N,∀ l≤q,∀ x∈Ω,
          ‖iteratedFDeriv ℝ j
            (fun s : P => iteratedFDeriv ℝ l (fun z => f (s,z)) x) t‖ ≤ M) →
        ∀ j≤N,
          ‖iteratedFDeriv ℝ j (domainSobolevForcingFamily Ω q f hf K hK hSupp) t‖
            ≤ C*M := by
  obtain ⟨C,hC,hSob⟩ := closedCoefficientSobolevCLM_norm_le_of_domain_jets Ω hΩ q
  refine ⟨C,hC,?_⟩
  intro f hf K hK hSupp t N M hM hResidual j hj
  let L := closedCoefficientSobolevCLM Ω q
  let F := commonSupportClosedCoefficientFamily q f hf K hK hSupp
  have hF : ContDiff ℝ ∞ F :=
    contDiff_commonSupportClosedCoefficientFamily q f hf K hK hSupp
  change ‖iteratedFDeriv ℝ j (L ∘ F) t‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hF.contDiffAt
    (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC hM)
  intro v
  let J := (iteratedFDeriv ℝ j F t) v
  let B : ℝ := M * ∏ i,‖v i‖
  have hB : 0 ≤ B := mul_nonneg hM (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hJ : ∀ l : Fin (q+1),∀ x∈Ω,‖J.val l x‖ ≤ B := by
    intro l x hx
    let eval := closedCoefficientJetEvaluationL q l x
    have he : eval ∘ F =
        (fun s : P => iteratedFDeriv ℝ l.val (fun z => f (s,z)) x) := by
      funext s
      simp only [F,Function.comp_apply,eval,closedCoefficientJetEvaluationL_apply,
        commonSupportClosedCoefficientFamily_val,commonSupportCoefficientFamily_jet]
    have hEval := eval.iteratedFDeriv_comp_left (x := t) hF.contDiffAt
      (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hBound : ‖(eval.compContinuousMultilinearMap (iteratedFDeriv ℝ j F t)) v‖ ≤ B := by
      rw [←hEval,he]
      exact ((iteratedFDeriv ℝ j
        (fun s : P => iteratedFDeriv ℝ l.val (fun z => f (s,z)) x) t).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right
          (hResidual j hj l.val (Nat.le_of_lt_succ l.isLt) x hx)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply,eval,closedCoefficientJetEvaluationL_apply,J] using hBound
  change ‖L J‖ ≤ _
  exact (hSob J B hB hJ).trans_eq (by dsimp [B];ring)

end WeightedCalderon.DistributionRegularity
