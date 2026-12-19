module
public import ActualFrequencyCutoffAmplitude
public import Proof.Manuscript.MovingTrace.OscillatoryPhaseJets
public import Proof.CalderonN.FiniteJetBoundCalculus

/-! True plane dephasing has uniform all-order compact jet bounds with the
precise semiclassical derivative loss. Adapted with attribution from
OpenAICalderon AnnularPoissonCorrection.uniform_dephase_jets and the pinned
OscillatoryPhaseJets proof, 606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause, Copyright 2026 Catalin I. Carstea and Lauri Oksanen.
This actual frequency/tangential domain needs no BallPoissonTube or
SignedPoissonCollar certificate. New composition: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def physicalPlaneDephase (h : ℝ) (q : X n × X n) : ℂ :=
  (Complex.exp (Complex.I *
    (ParametricLayerCoefficients.planePhase (fun ν : X n => ν) q/h : ℝ)))⁻¹

theorem physicalPlaneDephase_eq_exp (h : ℝ) (q : X n × X n) :
    physicalPlaneDephase h q=Complex.exp (Complex.I *
      (-ParametricLayerCoefficients.planePhase (fun ν : X n => ν) q/h : ℝ)) := by
  rw [physicalPlaneDephase,←Complex.exp_neg]
  congr 1
  simp only [neg_div,Complex.ofReal_neg,mul_neg]

theorem physicalPlaneDephase_contDiff (h : ℝ) :
    ContDiff ℝ ∞ (physicalPlaneDephase (n := n) h) := by
  rw [show physicalPlaneDephase (n := n) h=_ from funext (physicalPlaneDephase_eq_exp h)]
  exact (contDiff_const (c := Complex.I) |>.mul (Complex.ofRealCLM.contDiff.comp
    ((ParametricLayerCoefficients.planePhase_contDiff contDiff_id).neg.div_const h))).cexp

theorem uniform_physicalPlaneDephase_jets
    {J : Set (X n × X n)} (hJ : IsCompact J) (N : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ q∈J,∀ h : ℝ,0<h → h≤1 → ∀ j≤N,
      ‖iteratedFDeriv ℝ j (physicalPlaneDephase h) q‖≤B*h⁻¹^N := by
  let φ : X n × X n → ℝ :=
    -ParametricLayerCoefficients.planePhase (fun ν : X n => ν)
  have hφ : ContDiff ℝ ∞ φ :=
    (ParametricLayerCoefficients.planePhase_contDiff contDiff_id).neg
  have hA (i : Fin (N+1)) : ∃ A≥0,∀ q∈J,‖iteratedFDeriv ℝ i.val φ q‖≤A := by
    obtain ⟨A,hA⟩ := hJ.bddAbove_image
      ((hφ.continuous_iteratedFDeriv (by simp : (i.val : ℕ∞ω)≤∞)).norm.continuousOn)
    exact ⟨max 0 A,le_max_left _ _,fun q hq => (hA ⟨q,hq,rfl⟩).trans (le_max_right _ _)⟩
  choose A hA hBound using hA
  let B := 1+∑ i:Fin (N+1),A i
  have hB : 1≤B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i)
  refine ⟨(N.factorial:ℝ)*oscillatoryPhaseJetBound*B^N,
    by have := oscillatoryPhaseJetBound_nonneg;positivity,?_⟩
  intro q hq h hh hh1 j hj
  rw [show physicalPlaneDephase (n := n) h=
    (fun q => Complex.exp (Complex.I * (φ q/h : ℝ))) from funext (physicalPlaneDephase_eq_exp h)]
  refine norm_iteratedFDeriv_oscillatoryPhase_le (phase := φ) hφ.contDiffAt hB N
    (fun i _ hi => ?_) hh hh1 j hj
  let k : Fin (N+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (hBound k q hq).trans ((Finset.single_le_sum (fun i _ => hA i)
    (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one))

end WeightedCalderon.GreenSource
