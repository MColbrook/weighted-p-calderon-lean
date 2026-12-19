module

public import WholeQuadraticComposition
public import EuclideanSobolevNorms

/-!
# Full source quadratic composition estimate, including local domain and density

This is Lemma 3.4, source equation (9.6), for every n>=2 and integer m>n/2.
Coefficients are smooth only on Rn x B(0,2 delta); all canonical spatial/value
derivatives through order 2*m+2 are bounded there. Every tensor and output
component is included. Inputs are arbitrary genuine whole-space vector Hm
graphs, and the infinity norms use pointwise Euclidean length.
The local extension, its derivative preservation, smooth estimates,
bound-preserving density and nonlinear graph limit are all constructed.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
theorem source_quadratic_composition_estimate
    (n m : ℕ) (hn : 2 ≤ n) (hm : (n : ℝ) < 2*(m : ℝ))
    (δ A : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (C : Fin n → Fin n → (ℝ^n) × (ℝ^n) → ℝ^n)
      (hC : ∀ i j, ContDiffOn ℝ ∞ (C i j)
        {p | p.2 ∈ Metric.ball 0 (2*δ)}),
      (∀ i j, ∀ α β : List (Fin n), α.length+β.length ≤ 2*m+2 →
        ∀ p : (ℝ^n) × (ℝ^n), p.2 ∈ Metric.ball 0 (2*δ) →
          ‖vectorCoefficientWord (α.map Sum.inl ++ β.map Sum.inr) (C i j) p‖ ≤ A) →
      ∀ U V : WholeVectorHs n n m,
        wholeVectorInfinityNorm U+wholeVectorInfinityNorm V ≤ δ →
      ∃ W : WholeVectorHs n n m,
        wholeVectorBase W =ᵐ[volume]
          (fun x => vectorQuadraticReaction C x (wholeVectorBase U x) -
            vectorQuadraticReaction C x (wholeVectorBase V x)) ∧
        ‖W‖ ≤ K*euclideanQuadraticBudget U V := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨K,hK,hglobal⟩ :=
    exists_whole_vector_quadratic_composition_bound (n := n) (l := n) (r := n) hm
  refine ⟨K*max A 0,mul_nonneg hK (le_max_right _ _),?_⟩
  intro C hC hbound U V hsmall
  have hzero : (0 : ℝ^n) ∈ Metric.ball 0 (2*δ) :=
    Metric.mem_ball_self (by linarith)
  have hA : 0 ≤ A := (norm_nonneg _).trans
    (hbound (0 : Fin n) (0 : Fin n) [] [] (by simp) (0,0) hzero)
  have hext (i j : Fin n) := exists_global_coefficient_extension δ hδ (C i j) (hC i j)
  choose D hD hnear using hext
  have hclosed (z : ℝ^n) (hz : z ∈ Metric.closedBall 0 δ) :
      z ∈ Metric.ball 0 (2*δ) :=
    (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
  have hwords (i j : Fin n) :
      ∀ w : List (Fin n ⊕ Fin n), w.length ≤ 2*m+2 →
      ∀ p : (ℝ^n) × (ℝ^n), p.2 ∈ Metric.closedBall 0 δ →
        ‖vectorCoefficientWord w (D i j) p‖ ≤ A := by
    apply vectorCoefficientWord_bound_of_spatial_value_bounds (hD i j)
      {p : (ℝ^n) × (ℝ^n) | p.2 ∈ Metric.closedBall 0 δ} (2*m+2) A
    intro α β horder p hp
    rw [vectorCoefficientWord_eq_of_eventuallyEq (hnear i j p hp)]
    exact hbound i j α β horder p (hclosed p.2 hp)
  have hsmall' : ‖wholeVectorInfinityCLM hm U‖+‖wholeVectorInfinityCLM hm V‖ ≤ δ := by
    simpa only [wholeVectorInfinityCLM_norm] using hsmall
  obtain ⟨W,hbase,hnorm⟩ := hglobal δ A hδ hδ1 hA D hD
    (fun i j w hw x z hz => hwords i j w (by omega) (x,z)
      (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz))) U V hsmall'
  have heq (x z : ℝ^n) (hz : ‖z‖ ≤ δ) :
      vectorQuadraticReaction D x z = vectorQuadraticReaction C x z := by
    unfold vectorQuadraticReaction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hnear i j (x,z)
      (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz))).eq_of_nhds]
  have hUδ : ‖wholeVectorInfinityCLM hm U‖ ≤ δ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hsmall'
  have hVδ : ‖wholeVectorInfinityCLM hm V‖ ≤ δ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hsmall'
  refine ⟨W,?_,?_⟩
  · filter_upwards [hbase,ae_wholeVectorBase_norm_le hm U,
      ae_wholeVectorBase_norm_le hm V] with x hx hUx hVx
    rw [hx,heq x (wholeVectorBase U x) (hUx.trans hUδ),
      heq x (wholeVectorBase V x) (hVx.trans hVδ)]
  · simpa only [max_eq_left hA,wholeQuadraticBudget_eq_euclidean,mul_assoc] using hnorm


end

end WeightedCalderon.Nonlinear
