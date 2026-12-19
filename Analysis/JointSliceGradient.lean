module

public import LinearizedCutoffRemainder

/-! Genuine joint smoothness of the first-variable Euclidean gradient of
an actual smooth two-variable function. The gradient is the Mathlib
Fréchet gradient of the literal slice, identified with the first block
of the total Fréchet derivative. No smooth-slice witness is assumed.
Reuses Mathlib calculus and the Riesz isometry. New proof: Codex AI
Codex AI. This generic calculus retains dimension two. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open Set
open WeightedCalderon.WeakProblem

variable {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

 theorem firstSlice_hasFDerivAt (f : Space n × P → ℝ) (x : Space n) (y : P)
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasFDerivAt (fun z => f (z,y))
      ((fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inl ℝ (Space n) P)) x := by
  have hi : HasFDerivAt (fun z : Space n => (z,y))
      (ContinuousLinearMap.inl ℝ (Space n) P) x := by
    convert! ((ContinuousLinearMap.inl ℝ (Space n) P).hasFDerivAt (x := x)).add_const (0,y) using 1
    ext <;> simp
  exact hf.hasFDerivAt.comp x hi

 theorem firstSlice_gradient_contDiffOn
    (U : Set (Space n)) (V : Set P) (hU : IsOpen U) (hV : IsOpen V)
    (f : Space n × P → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (U ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Space n × P => gradient (fun x => f (x,z.2)) z.1) (U ×ˢ V) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) (U ×ˢ V) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen (hU.prod hV)).mp hf |>.2
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (Space n) P)) (U ×ˢ V) :=
    hd.clm_comp contDiffOn_const
  have hg := (InnerProductSpace.toDual ℝ (Space n)).symm.contDiff.comp_contDiffOn hc
  apply hg.congr
  intro z hz
  change gradient (fun x => f (x,z.2)) z.1 =
    (InnerProductSpace.toDual ℝ (Space n)).symm ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (Space n) P))
  unfold gradient
  rw [(firstSlice_hasFDerivAt f z.1 z.2
    ((hf.contDiffAt ((hU.prod hV).mem_nhds hz)).differentiableAt (by simp))).fderiv]

end WeightedCalderon.GreenSource
end
