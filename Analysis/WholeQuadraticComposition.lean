module

public import WholeQuadraticReactionLimit

/-!
# The full quadratic composition estimate for general whole-space Hm inputs

The input classes are genuine Hilbert vector Sobolev graphs.
L-infinity uses the genuine Euclidean-valued essential-supremum class.
Every smooth approximation preserves the exact joint bound. Strong graph
completion identifies the literal nonlinear expression, and the sharp
two-term estimate passes to its limit without any regularity premise.
The local coefficient-domain specialization is a separate theorem.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions Topology

noncomputable section

variable {n l r m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem tendsto_wholeQuadraticBudget
    (hm : (n : ℝ) < 2*(m : ℝ))
    (U V : ℕ → WholeVectorHs n l m) (u v : WholeVectorHs n l m)
    (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun j => wholeQuadraticBudget hm (U j) (V j)) atTop
      (𝓝 (wholeQuadraticBudget hm u v)) := by
  let J := wholeVectorInfinityCLM (n := n) (l := l) hm
  have hJU := (J.continuous.tendsto u).comp hU
  have hJV := (J.continuous.tendsto v).comp hV
  have hJsub := (J.continuous.tendsto (u-v)).comp (hU.sub hV)
  exact ((hJU.norm.add hJV.norm).mul (hU.sub hV).norm).add
    ((hU.norm.add hV.norm).mul hJsub.norm)

set_option maxHeartbeats 1000000 in
theorem exists_whole_vector_quadratic_composition_bound
    (hm : (n : ℝ) < 2*(m : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ A : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ A →
      ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
        (hC : ∀ i j, ContDiff ℝ ∞ (C i j)),
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m+1 →
        ∀ x z, ‖z‖ ≤ δ → ‖vectorCoefficientWord w (C i j) (x,z)‖ ≤ A) →
      ∀ U V : WholeVectorHs n l m,
        ‖wholeVectorInfinityCLM hm U‖+‖wholeVectorInfinityCLM hm V‖ ≤ δ →
      ∃ W : WholeVectorHs n r m,
        wholeVectorBase W =ᵐ[volume]
          (fun x => vectorQuadraticReaction C x (wholeVectorBase U x) -
            vectorQuadraticReaction C x (wholeVectorBase V x)) ∧
        ‖W‖ ≤ K*A*wholeQuadraticBudget hm U V := by
  obtain ⟨K,hK,hsharp⟩ :=
    exists_smoothQuadraticGraph_sharp_bound (n := n) (l := l) (r := r) m
  refine ⟨K,hK,?_⟩
  intro δ A hδ hδ1 hA C hC hcoeff U V hsmall
  obtain ⟨f,g,hf,hg,hjoint⟩ :=
    exists_joint_bounded_smoothVector_approximation hm δ hδ U V hsmall
  have hfδ (j : ℕ) : lpNorm (smoothVectorValue (f j)) ∞ volume ≤ δ :=
    (le_add_of_nonneg_right lpNorm_nonneg).trans (hjoint j)
  have hgδ (j : ℕ) : lpNorm (smoothVectorValue (g j)) ∞ volume ≤ δ :=
    (le_add_of_nonneg_left lpNorm_nonneg).trans (hjoint j)
  obtain ⟨WF,hWF,hWFbase⟩ :=
    exists_wholeQuadraticGraph_limit hm δ A hδ.le hδ1 hA C hC hcoeff f U hf hfδ
  obtain ⟨WG,hWG,hWGbase⟩ :=
    exists_wholeQuadraticGraph_limit hm δ A hδ.le hδ1 hA C hC hcoeff g V hg hgδ
  refine ⟨WF-WG,(wholeVectorBase_sub_ae WF WG).trans (hWFbase.sub hWGbase),?_⟩
  have hnorm (j : ℕ) :
      ‖smoothVectorQuadraticGraph m C hC (f j)-smoothVectorQuadraticGraph m C hC (g j)‖ ≤
      K*A*wholeQuadraticBudget hm (smoothVectorSobolev m (f j)) (smoothVectorSobolev m (g j)) := by
    rw [wholeQuadraticBudget_smooth]
    exact hsharp δ A hδ1 hA C hC hcoeff (f j) (g j) (hjoint j)
  exact le_of_tendsto_of_tendsto' (hWF.sub hWG).norm
    ((tendsto_const_nhds (x := K*A)).mul (tendsto_wholeQuadraticBudget hm _ _ U V hf hg)) hnorm


end

end WeightedCalderon.Nonlinear
