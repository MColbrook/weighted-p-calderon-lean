module

public import SmoothQuadraticGraphBounds
public import WholeVectorConvergence
public import TameSequenceCompletion

/-!
# Strong Sobolev limits of the actual quadratic reaction

The smooth ball-wise tame estimate proves the output sequence is Cauchy.
The Sobolev embedding identifies its actual vector base with the literal
quadratic composition. No composition membership, regularity or bound is
assumed for the nonsmooth input.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions Topology

noncomputable section

variable {n l r m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem vectorQuadraticReaction_contDiff
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) :
    ContDiff ℝ ∞ (fun p : (ℝ^n) × (ℝ^l) => vectorQuadraticReaction C p.1 p.2) := by
  apply (contDiff_piLp (p := (2 : ℝ≥0∞))).mpr
  intro a
  simpa only [vectorQuadraticReaction_apply] using!
    quadraticScalarReaction_contDiff (fun i j p => C i j p a)
      (fun i j => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hC i j))

set_option maxHeartbeats 800000 in
theorem exists_wholeQuadraticGraph_limit
    (hm : (n : ℝ) < 2*(m : ℝ))
    (δ A : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A)
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
    (hcoeff : ∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m+1 →
      ∀ x z, ‖z‖ ≤ δ → ‖vectorCoefficientWord w (C i j) (x,z)‖ ≤ A)
    (f : ℕ → Fin l → CompactScalar n) (U : WholeVectorHs n l m)
    (hf : Tendsto (fun j => smoothVectorSobolev m (f j)) atTop (𝓝 U))
    (hsmall : ∀ j, lpNorm (smoothVectorValue (f j)) ∞ volume ≤ δ) :
    ∃ W : WholeVectorHs n r m,
      Tendsto (fun j => smoothVectorQuadraticGraph m C hC (f j)) atTop (𝓝 W) ∧
      wholeVectorBase W =ᵐ[volume]
        (fun x => vectorQuadraticReaction C x (wholeVectorBase U x)) := by
  obtain ⟨K,hK,hball⟩ :=
    exists_smoothQuadraticGraph_ball_bound (n := n) (l := l) (r := r) m
  let u (j : ℕ) := smoothVectorSobolev m (f j)
  let v (j : ℕ) := smoothVectorQuadraticGraph m C hC (f j)
  have htame (j k : ℕ) : ‖v j-v k‖ ≤ (K*A) *
      (δ * ‖u j-u k‖ + (‖u j‖+‖u k‖) *
        ‖wholeVectorInfinityCLM hm (u j-u k)‖) := by
    have hh := hball δ A hδ hδ1 hA C hC hcoeff (f j) (f k) (hsmall j) (hsmall k)
    have hsub : smoothVectorSobolev m (f j-f k) = u j-u k :=
      (smoothVectorSobolevLinear m).map_sub _ _
    simpa only [← hsub,wholeVectorInfinityCLM_smooth_norm,
      smoothBallQuadraticBudget,smoothVectorSobolevNorm,u,v,mul_assoc] using hh
  obtain ⟨W,hW⟩ := exists_limit_of_tame_differences
    (wholeVectorInfinityCLM (n := n) (l := l) hm) δ (K*A)
    hδ (mul_nonneg hK hA) u v U hf htame
  refine ⟨W,hW,?_⟩
  have hUae := ae_wholeVectorBase_tendsto hm u U hf
  have hWae := ae_wholeVectorBase_tendsto hm v W hW
  have hfae : ∀ᵐ x ∂volume, ∀ j : ℕ,
      wholeVectorBase (u j) x = smoothVectorValue (f j) x :=
    ae_all_iff.mpr (fun j => smoothVectorSobolev_base_ae (f j))
  have hvae : ∀ᵐ x ∂volume, ∀ j : ℕ,
      wholeVectorBase (v j) x = vectorQuadraticReaction C x (smoothVectorValue (f j) x) :=
    ae_all_iff.mpr (fun j => smoothVectorQuadraticGraph_base_ae m C hC (f j))
  filter_upwards [hUae,hWae,hfae,hvae] with x hxU hxW hxf hxv
  have hin : Tendsto (fun j => smoothVectorValue (f j) x) atTop
      (𝓝 (wholeVectorBase U x)) := hxU.congr (fun j => hxf j)
  have hout : Tendsto (fun j => vectorQuadraticReaction C x (smoothVectorValue (f j) x))
      atTop (𝓝 (wholeVectorBase W x)) := hxW.congr (fun j => hxv j)
  have hcont : Continuous (fun z : ℝ^l => vectorQuadraticReaction C x z) :=
    (vectorQuadraticReaction_contDiff C hC).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique hout ((hcont.tendsto _).comp hin)


end

end WeightedCalderon.Nonlinear
