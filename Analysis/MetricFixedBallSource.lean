module

public import Proof.CalderonN.FixedBallWeakSource
public import Proof.CalderonN.WeakFixedBallSmooth
public import Proof.CalderonN.CutoffSourceRepresentative
public import Proof.CalderonN.ClassicalSourceEquation

/-! A genuine unshifted local source solution in EVERY positive dimension.

The weak existence proof is the actual hsolve fragment of pinned
OpenAICalderon Proof/CalderonN/FixedBallWeakSource.lean, commit
606ebcb3305a1780744151f8455e6ab81243e8fc (BSD-3-Clause and bundled
notices). Its later n>=3 critical Sobolev NORM estimate is not used.
The selected dimension-free interior reconstruction then constructs a
globally smooth compact representative solving the actual scalar source
equation on the three-quarter ball. No NativeInverseRegularity or
classical-solution certificate is an input. In particular n=2 is retained.
New extraction/assembly: Codex AI. -/

@[expose] public section
noncomputable section

namespace CalderonN

open Set Filter MeasureTheory Metric TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal ContDiff Gradient Distributions Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem exists_fixedBall_weak_source_unshifted (hn : 0 < n)
    {a : X n → Mat n} (ha : Continuous a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi)
    (F : MeasureTheory.Lp ℝ 2 ((volume : Measure (X n)).restrict
      (fixedBallOpens n : Set (X n)))) :
    ∃ u : FixedBallH1Zero n, IsWeakSolutionDirichlet a 0 0 F u := by
  cases n with
  | zero => omega
  | succ k =>
      let b : X (k+1) → X (k+1) := 0
      let c : X (k+1) → ℝ := 0
      let μ := (volume : Measure (X (k+1))).restrict (fixedBallOpens (k+1))
      have hb : AEStronglyMeasurable b μ := aestronglyMeasurable_const
      have hc : AEStronglyMeasurable c μ := aestronglyMeasurable_const
      have hsmall : (0 : ℝ) * (2 * 1) < lo := by simpa using he.1
      have hB : (fixedBallOpens (k+1) : Set (X (k+1))) ⊆ ball 0 (1:ℝ) := Subset.rfl
      obtain ⟨u,hu,_⟩ := he.existsUnique_isWeakSolutionDirichlet_of_subset_ball
        (b := b) (c := c) (beta := 0) (gamma := 0)
        ha.aestronglyMeasurable hb hc le_rfl (by simp [b]) (by simp [c]) (by simp [c])
        zero_le_one hB hsmall F
      exact ⟨u,hu⟩

theorem exists_fixedBall_classical_source_unshifted [NeZero n]
    {a : X n → Mat n} (ha : ContDiff ℝ ∞ a) {lo hi : ℝ}
    (he : UniformlyEllipticOn (fixedBallOpens n : Set (X n)) a lo hi)
    (f : X n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ b : X n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      EqOn (negativeBallDivergence a b) f (ball (0 : X n) (3/4)) := by
  let μ := (volume : Measure (X n)).restrict (fixedBallOpens n)
  have hfLp : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hfc
  let F := hfLp.toLp f
  have hF : ⇑F =ᵐ[μ] f := hfLp.coeFn_toLp
  obtain ⟨u,hu⟩ := exists_fixedBall_weak_source_unshifted
    (NeZero.pos n) ha.continuous he F
  obtain ⟨b₀,hb₀,hb₀eq⟩ := exists_fixedBall_smooth_interior_rep ha he hf hF hu
  obtain ⟨D,hD,hRep⟩ := exists_cutoff_source_rep_bound (n := n)
  obtain ⟨b,hb,hbc,hbeq,_hbGrad,_hbNorm⟩ :=
    hRep (u : FixedBallH1 n) b₀ hb₀ hb₀eq
  let U : Opens (X n) := ⟨ball (0 : X n) (3/4),isOpen_ball⟩
  have hUB : U ≤ fixedBallOpens n := ball_subset_ball (by norm_num)
  exact ⟨b,hb,hbc,
    negativeBallDivergence_eq_of_interior_representation hUB ha hf hb u hbeq F hF hu⟩

end CalderonN
end
