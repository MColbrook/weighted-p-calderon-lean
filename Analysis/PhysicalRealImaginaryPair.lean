module
public import PhysicalDephasedRapidJets
public import PhysicalPoissonConormalTraceJets

/-! The genuine complex DN readout is formed from its actual two real
components. Norm bounds concern standard full iterated Frechet derivatives.
Codex AI; Mathlib linear-isometry and scalar jet
identities are reused with the preceding attributed physical estimates. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def realImagPair (f g : P → ℝ) (q : P) : ℂ := (f q : ℂ)+Complex.I*(g q : ℂ)

theorem realImagPair_contDiffOn {U : Set P} {f g : P → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (realImagPair f g) U :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn hf).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hg).const_smul Complex.I)

theorem realImagPair_jet_bound {f g : P → ℝ} {q : P}
    (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q)
    (j : ℕ) (C : ℝ)
    (hfj : ‖iteratedFDeriv ℝ j f q‖≤C) (hgj : ‖iteratedFDeriv ℝ j g q‖≤C) :
    ‖iteratedFDeriv ℝ j (realImagPair f g) q‖≤2*C := by
  have hfc : ContDiffAt ℝ ∞ (fun q => (f q : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q hf
  have hgc : ContDiffAt ℝ ∞ (fun q => (g q : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q hg
  have hfi : ‖iteratedFDeriv ℝ j (fun q => (f q : ℂ)) q‖≤C := by
    exact (Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hf.of_le (by simp)) le_rfl).le.trans hfj
  have hgi : ‖iteratedFDeriv ℝ j (fun q => (g q : ℂ)) q‖≤C := by
    exact (Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hg.of_le (by simp)) le_rfl).le.trans hgj
  change ‖iteratedFDeriv ℝ j (fun q => (f q : ℂ)+Complex.I • (g q : ℂ)) q‖≤2*C
  rw [fun_iteratedFDeriv_add_apply (hfc.of_le (by simp)) ((hgc.const_smul Complex.I).of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (hgc.of_le (by simp))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun q => (f q : ℂ)) q‖+
      ‖Complex.I • iteratedFDeriv ℝ j (fun q => (g q : ℂ)) q‖ := norm_add_le _ _
    _ = ‖iteratedFDeriv ℝ j (fun q => (f q : ℂ)) q‖+
      ‖iteratedFDeriv ℝ j (fun q => (g q : ℂ)) q‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    _ ≤ 2*C := by linarith

end WeightedCalderon.GreenSource
