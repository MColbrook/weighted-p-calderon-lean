module

public import LocalCoefficientExtension
public import ContinuousInfinityBounds

/-!
# Smooth quadratic composition on exactly the manuscript's coefficient ball

The coefficient is only smooth on Rn x B(0,2 delta). The input range is
the closed delta ball, controlled by the actual Euclidean L-infinity norm.
All derivatives are genuine spatial/value partials through 2*m+2.
The extension is constructed and every derivative agrees on that range.
This theorem still has smooth compact inputs; general Hm inputs follow
in the separately checked density extension.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

variable {n l r : ℕ} [NeZero n]

theorem smoothAffineVector_norm_le
    (f g : Fin l → CompactScalar n) (δ : ℝ)
    (hsmall : lpNorm (smoothVectorValue f) ∞ volume +
      lpNorm (smoothVectorValue g) ∞ volume ≤ δ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ^n) :
    ‖smoothAffineVector f g (x,t)‖ ≤ δ := by
  rw [smoothAffineVector_eq_value]
  exact (smoothVectorValue_pointwise_le ((1-t) • g + t • f) x).trans
    ((smoothVectorValue_lpNorm_affine_le f g t ht.1 ht.2).trans hsmall)

theorem exists_smooth_local_vector_quadratic_composition_bound
    (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
      (hC : ∀ i j, ContDiffOn ℝ ∞ (C i j)
        {p | p.2 ∈ Metric.ball 0 (2 * δ)}),
      (∀ i j, ∀ α : List (Fin n), ∀ β : List (Fin l),
        α.length + β.length ≤ 2*m+2 →
        ∀ p : (ℝ^n) × (ℝ^l), p.2 ∈ Metric.ball 0 (2 * δ) →
          ‖vectorCoefficientWord (α.map Sum.inl ++ β.map Sum.inr) (C i j) p‖ ≤ A) →
      ∀ f g : Fin l → CompactScalar n,
        lpNorm (smoothVectorValue f) ∞ volume +
          lpNorm (smoothVectorValue g) ∞ volume ≤ δ →
      ∃ U : WholeVectorHs n r m,
        wholeVectorBase U =ᵐ[volume]
          (fun x => vectorQuadraticReaction C x (smoothVectorValue f x) -
            vectorQuadraticReaction C x (smoothVectorValue g x)) ∧
        ‖U‖ ≤ K * smoothQuadraticBudget m f g := by
  obtain ⟨K,hK,hsmooth⟩ :=
    exists_smooth_vector_quadratic_composition_bound (n := n) (l := l) (r := r) m
  refine ⟨K*A, mul_nonneg hK hA, ?_⟩
  intro C hC hbound f g hsmall
  have hext (i j : Fin l) := exists_global_coefficient_extension δ hδ (C i j) (hC i j)
  choose D hD hnear using hext
  have hclosed (z : ℝ^l) (hz : z ∈ Metric.closedBall 0 δ) :
      z ∈ Metric.ball 0 (2*δ) := by
    exact (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
  have hwords (i j : Fin l) :
      ∀ w : List (Fin n ⊕ Fin l), w.length ≤ 2*m+2 →
      ∀ p : (ℝ^n) × (ℝ^l), p.2 ∈ Metric.closedBall 0 δ →
        ‖vectorCoefficientWord w (D i j) p‖ ≤ A := by
    apply vectorCoefficientWord_bound_of_spatial_value_bounds (hD i j)
      {p : (ℝ^n) × (ℝ^l) | p.2 ∈ Metric.closedBall 0 δ} (2*m+2) A
    intro α β horder p hp
    rw [vectorCoefficientWord_eq_of_eventuallyEq (hnear i j p hp)]
    exact hbound i j α β horder p (hclosed p.2 hp)
  obtain ⟨U,hbase,hnorm⟩ := hsmooth D hD f g A hA (hsmall.trans hδ1)
    (fun i j w hw t ht x =>
      hwords i j w (by omega) (x,smoothAffineVector f g (x,t))
        (Metric.mem_closedBall.mpr (by
          simpa only [dist_zero_right] using smoothAffineVector_norm_le f g δ hsmall t ht x)))
  have heq (v : Fin l → CompactScalar n)
      (hv : ∀ x, ‖smoothVectorValue v x‖ ≤ δ) (x : ℝ^n) :
      vectorQuadraticReaction D x (smoothVectorValue v x) =
        vectorQuadraticReaction C x (smoothVectorValue v x) := by
    unfold vectorQuadraticReaction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(hnear i j (x,smoothVectorValue v x)
      (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hv x))).eq_of_nhds]
  have hf (x : ℝ^n) : ‖smoothVectorValue f x‖ ≤ δ :=
    (smoothVectorValue_pointwise_le f x).trans
      ((le_add_of_nonneg_right lpNorm_nonneg).trans hsmall)
  have hg (x : ℝ^n) : ‖smoothVectorValue g x‖ ≤ δ :=
    (smoothVectorValue_pointwise_le g x).trans
      ((le_add_of_nonneg_left lpNorm_nonneg).trans hsmall)
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hbase] with x hx
    rw [hx, heq f hf x, heq g hg x]
  · simpa only [mul_assoc] using hnorm


end

end WeightedCalderon.Nonlinear
