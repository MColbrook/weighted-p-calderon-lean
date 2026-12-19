module
public import SmoothingAngularJets

/-! Complex product jets from the actual mixed derivatives.
A finite operator-norm constant is fixed BEFORE the function and the point.
The real product-jet theorem and actual real/imaginary reconstruction are
reused; no full product derivative bound is a premise. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPaper
open WeightedCalderon.OscillatoryKernel WeightedCalderon.GreenSource
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_complex_mixed_to_joint_jet_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : P × E → ℂ), ContDiff ℝ ∞ f →
      ∀ (p : P) (x : E) (M : ℝ), 0 ≤ M →
      (∀ j ≤ k, ∀ l ≤ k, ‖angularMixedJet j l
        (fun p x => f (p,x)) p x‖ ≤ M) →
      ‖iteratedFDeriv ℝ k f (p,x)‖ ≤ C*M := by
  let T (L : ℂ →L[ℝ] ℝ) (l : ℕ) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin l => E) ℂ ℝ L
  let K : ℝ := 1 + ∑ l : Fin (k+1),
    (‖T Complex.reCLM l.val‖ + ‖T Complex.imCLM l.val‖)
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  have hKR (l : ℕ) (hl : l ≤ k) : ‖T Complex.reCLM l‖ ≤ K := by
    let i : Fin (k+1) := ⟨l,by omega⟩
    have hs := Finset.single_le_sum
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k+1)))) =>
        add_nonneg (norm_nonneg (T Complex.reCLM i.val))
          (norm_nonneg (T Complex.imCLM i.val)))
      (Finset.mem_univ i)
    change ‖T Complex.reCLM l‖ ≤ 1 + _
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hs.trans (le_add_of_nonneg_left zero_le_one))
  have hKI (l : ℕ) (hl : l ≤ k) : ‖T Complex.imCLM l‖ ≤ K := by
    let i : Fin (k+1) := ⟨l,by omega⟩
    have hs := Finset.single_le_sum
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k+1)))) =>
        add_nonneg (norm_nonneg (T Complex.reCLM i.val))
          (norm_nonneg (T Complex.imCLM i.val)))
      (Finset.mem_univ i)
    change ‖T Complex.imCLM l‖ ≤ 1 + _
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (hs.trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨2*((2:ℝ)^k*K),by positivity,?_⟩
  intro f hf p x M hM hB
  have hScalar (L : ℂ →L[ℝ] ℝ)
      (hL : ∀ l ≤ k, ‖T L l‖ ≤ K) :
      ‖iteratedFDeriv ℝ k (fun q => L (f q)) (p,x)‖ ≤
        (2:ℝ)^k*(K*M) := by
    apply norm_joint_jet_le_two_pow_mul_mixed _
      (L.contDiff.comp hf) p x k (mul_nonneg hK.le hM)
    intro j hj l hl
    exact (norm_angularMixedJet_postcomp_le f hf L j l p x).trans
      (mul_le_mul (hL l hl) (hB j hj l hl) (norm_nonneg _) hK.le)
  have hr := hScalar Complex.reCLM hKR
  have hi := hScalar Complex.imCLM hKI
  have hRead : realImagPair (fun q => (f q).re) (fun q => (f q).im) = f := by
    funext q
    apply Complex.ext <;> simp [realImagPair]
  have hh := realImagPair_jet_bound
    (Complex.reCLM.contDiff.comp hf).contDiffAt
    (Complex.imCLM.contDiff.comp hf).contDiffAt
    k ((2:ℝ)^k*(K*M)) hr hi
  change ‖iteratedFDeriv ℝ k
    (realImagPair (fun q => (f q).re) (fun q => (f q).im)) (p,x)‖ ≤
      2*((2:ℝ)^k*(K*M)) at hh
  rw [hRead] at hh
  convert hh using 1 <;> ring

end WeightedCalderon.DistributionRegularity
