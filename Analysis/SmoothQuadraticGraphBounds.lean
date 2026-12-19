module

public import SmoothQuadraticGraphs
public import WholeVectorDensity

/-!
# Sharp and ball-wise tame estimates for the actual canonical reaction graph

The constructed graph is identified by its actual vector base.
Both estimates therefore concern the same genuine nonlinear reaction.
The sharp budget uses the Euclidean L-infinity observation on Hm.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

variable {n l r m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def wholeQuadraticBudget (hm : (n : ℝ) < 2*(m : ℝ))
    (U V : WholeVectorHs n l m) : ℝ :=
  (‖wholeVectorInfinityCLM hm U‖+‖wholeVectorInfinityCLM hm V‖) * ‖U-V‖ +
    (‖U‖+‖V‖) * ‖wholeVectorInfinityCLM hm (U-V)‖

theorem wholeQuadraticBudget_smooth (hm : (n : ℝ) < 2*(m : ℝ))
    (f g : Fin l → CompactScalar n) :
    wholeQuadraticBudget hm (smoothVectorSobolev m f) (smoothVectorSobolev m g) =
      smoothQuadraticBudget m f g := by
  have hsub : smoothVectorSobolev m (f-g) =
      smoothVectorSobolev m f-smoothVectorSobolev m g :=
    (smoothVectorSobolevLinear m).map_sub f g
  simp only [wholeQuadraticBudget,← hsub,wholeVectorInfinityCLM_smooth_norm,
    smoothQuadraticBudget,smoothVectorSobolevNorm]

theorem smoothVectorQuadraticGraph_difference_of_base (m : ℕ)
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (f g : Fin l → CompactScalar n)
    (U : WholeVectorHs n r m)
    (hbase : wholeVectorBase U =ᵐ[volume]
      (fun x => vectorQuadraticReaction C x (smoothVectorValue f x) -
        vectorQuadraticReaction C x (smoothVectorValue g x))) :
    U = smoothVectorQuadraticGraph m C hC f-smoothVectorQuadraticGraph m C hC g := by
  apply wholeVectorHs_ext_of_base_ae
  exact hbase.trans ((wholeVectorBase_sub_ae _ _).trans
    ((smoothVectorQuadraticGraph_base_ae m C hC f).sub
      (smoothVectorQuadraticGraph_base_ae m C hC g))).symm

theorem exists_smoothQuadraticGraph_sharp_bound (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ A : ℝ), δ ≤ 1 → 0 ≤ A →
      ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
        (hC : ∀ i j, ContDiff ℝ ∞ (C i j)),
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m+1 →
        ∀ x z, ‖z‖ ≤ δ → ‖vectorCoefficientWord w (C i j) (x,z)‖ ≤ A) →
      ∀ f g : Fin l → CompactScalar n,
        lpNorm (smoothVectorValue f) ∞ volume +
          lpNorm (smoothVectorValue g) ∞ volume ≤ δ →
      ‖smoothVectorQuadraticGraph m C hC f-smoothVectorQuadraticGraph m C hC g‖ ≤
        K*A*smoothQuadraticBudget m f g := by
  obtain ⟨K,hK,hs⟩ :=
    exists_smooth_vector_quadratic_composition_bound (n := n) (l := l) (r := r) m
  refine ⟨K,hK,?_⟩
  intro δ A hδ1 hA C hC hcoeff f g hsmall
  obtain ⟨U,hbase,hn⟩ := hs C hC f g A hA (hsmall.trans hδ1)
    (fun i j w hw t ht x => hcoeff i j w hw x (smoothAffineVector f g (x,t))
      (smoothAffineVector_norm_le f g δ hsmall t ht x))
  rw [← smoothVectorQuadraticGraph_difference_of_base m C hC f g U hbase]
  exact hn

theorem exists_smoothQuadraticGraph_ball_bound (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ A : ℝ), 0 ≤ δ → δ ≤ 1 → 0 ≤ A →
      ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
        (hC : ∀ i j, ContDiff ℝ ∞ (C i j)),
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m+1 →
        ∀ x z, ‖z‖ ≤ δ → ‖vectorCoefficientWord w (C i j) (x,z)‖ ≤ A) →
      ∀ f g : Fin l → CompactScalar n,
        lpNorm (smoothVectorValue f) ∞ volume ≤ δ →
        lpNorm (smoothVectorValue g) ∞ volume ≤ δ →
      ‖smoothVectorQuadraticGraph m C hC f-smoothVectorQuadraticGraph m C hC g‖ ≤
        K*A*smoothBallQuadraticBudget m δ f g := by
  obtain ⟨K,hK,hs⟩ :=
    exists_smooth_vector_quadratic_composition_ball_bound (n := n) (l := l) (r := r) m
  refine ⟨K,hK,?_⟩
  intro δ A hδ hδ1 hA C hC hcoeff f g hf hg
  obtain ⟨U,hbase,hn⟩ := hs δ A hδ hδ1 hA C hC hcoeff f g hf hg
  rw [← smoothVectorQuadraticGraph_difference_of_base m C hC f g U hbase]
  exact hn


end

end WeightedCalderon.Nonlinear
