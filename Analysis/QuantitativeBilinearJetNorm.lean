module
public import FiniteBilinearProductJetHolder

/-! Explicit actual finite bilinear jet NORM bound. The constant is linear
in each input jet budget and is the kernel-proved binomial sum. It is used
with one FIXED chart/cutoff field to obtain a bounded C2,alpha operator,
not just a qualitative finite composition assertion.
Codex AI; attributed Mathlib actual bilinear
derivative bound, finite sums and norm monotonicity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_bilinear_jet_norm_bound
    {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (B : E →L[ℝ] F →L[ℝ] G) (f : X → E) (g : X → F)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (x : X)
    (Mf Mg : ℝ≥0)
    (hF : ∀ j≤k,‖iteratedFDeriv ℝ j f x‖≤(Mf : ℝ))
    (hG : ∀ j≤k,‖iteratedFDeriv ℝ j g x‖≤(Mg : ℝ)) :
    ‖iteratedFDeriv ℝ k (fun y => B (f y) (g y)) x‖≤
      ((‖B‖₊*(∑ j∈Finset.range (k+1),(k.choose j : ℝ≥0))*Mf*Mg : ℝ≥0) : ℝ) := by
  calc
    _≤‖B‖*∑ j∈Finset.range (k+1),(k.choose j : ℝ)*
        ‖iteratedFDeriv ℝ j f x‖*‖iteratedFDeriv ℝ (k-j) g x‖ :=
      B.norm_iteratedFDeriv_le_of_bilinear hf hg x le_rfl
    _≤‖B‖*∑ j∈Finset.range (k+1),(k.choose j : ℝ)*(Mf : ℝ)*(Mg : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hF j hjk) (by positivity))
        (hG (k-j) (Nat.sub_le k j)) (norm_nonneg _) (by positivity)
    _=_ := by
      simp only [NNReal.coe_mul,NNReal.coe_sum,NNReal.coe_natCast,coe_nnnorm]
      rw [←Finset.sum_mul,←Finset.sum_mul]
      ring

end WeightedCalderon.CriticalRegularity
