module

public import SmoothLocalQuadraticComposition

/-!
# Smooth quadratic difference bounds for two inputs in the same value ball

This auxiliary estimate permits both inputs to fill the closed delta ball.
It supplies the Cauchy estimate in the Sobolev density extension. The main
source estimate retains the sharper sum of input L-infinity norms.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions

noncomputable section

variable {n l r : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smoothVectorValue_lpNorm_convex_le
    (f g : Fin l → CompactScalar n) (δ : ℝ)
    (hf : lpNorm (smoothVectorValue f) ∞ volume ≤ δ)
    (hg : lpNorm (smoothVectorValue g) ∞ volume ≤ δ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    lpNorm (smoothVectorValue ((1-t) • g + t • f)) ∞ volume ≤ δ := by
  rw [smoothVectorValue_add, smoothVectorValue_smul, smoothVectorValue_smul]
  have hn := lpNorm_add_le ((smoothVectorValue_memLp g ∞).const_smul (1-t))
    (g := t • smoothVectorValue f) (by simp)
  simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hn
  calc
    _ ≤ (1-t) * lpNorm (smoothVectorValue g) ∞ volume +
        t * lpNorm (smoothVectorValue f) ∞ volume := hn
    _ ≤ (1-t) * δ + t * δ := add_le_add
      (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hf ht.1)
    _ = δ := by ring

def smoothBallQuadraticBudget (m : ℕ) (δ : ℝ) (f g : Fin l → CompactScalar n) : ℝ :=
  δ * smoothVectorSobolevNorm m (f-g) +
    (smoothVectorSobolevNorm m f + smoothVectorSobolevNorm m g) *
      lpNorm (smoothVectorValue (f-g)) ∞ volume

set_option maxHeartbeats 800000 in
theorem exists_smooth_scalar_quadratic_composition_ball_bound (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ A : ℝ), 0 ≤ δ → δ ≤ 1 → 0 ≤ A →
      ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
        (hC : ∀ i j, ContDiff ℝ ∞ (C i j)),
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m+1 →
        ∀ x z, ‖z‖ ≤ δ → |coefficientWord w (C i j) (x,z)| ≤ A) →
      ∀ f g : Fin l → CompactScalar n,
        lpNorm (smoothVectorValue f) ∞ volume ≤ δ →
        lpNorm (smoothVectorValue g) ∞ volume ≤ δ →
      ∃ U : WkpSpaceOn n m 2 univ,
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
          (fun x => quadraticScalarReaction C x (smoothVectorValue f x) -
            quadraticScalarReaction C x (smoothVectorValue g x)) ∧
        ‖U‖ ≤ K * A * smoothBallQuadraticBudget m δ f g := by
  obtain ⟨K,hK,hdir⟩ := exists_quadraticDirectional_sobolev_bound (n := n) (l := l) m
  let N : ℝ := Fintype.card (DerivIndex n m)
  refine ⟨N*K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro δ A hδ hδ1 hA C hC hcoeff f g hf hg
  let D := f-g
  let D0 := lpNorm (smoothVectorValue D) ∞ volume
  let ZH := smoothVectorSobolevNorm m f + smoothVectorSobolevNorm m g
  let DH := smoothVectorSobolevNorm m D
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ U : WkpSpaceOn n m 2 univ,
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
          (fun x => smoothQuadraticPath C f g (x,t)) ∧
        ‖U‖ ≤ K * A * smoothBallQuadraticBudget m δ f g := by
    let ψ := (1-t) • g + t • f
    have hc : ∀ j, HasCompactSupport
        (substitutionFactorInput (smoothVectorValue ψ)
          (fun a Y => smoothVectorValue D Y a) j) := by
      rintro (j | j)
      · exact (ψ j).hasCompactSupport
      · exact (D j).hasCompactSupport
    have hψ := smoothVectorValue_lpNorm_convex_le f g δ hf hg t ht
    obtain ⟨U,hbase,hn⟩ := hdir C hC (smoothVectorValue ψ)
      (smoothVectorValue_contDiff ψ) (smoothVectorValue D)
      (fun a => (D a).contDiff) hc A hA
      (fun i j w hw x => hcoeff i j w hw x (smoothVectorValue ψ x)
        ((smoothVectorValue_pointwise_le ψ x).trans hψ))
      δ D0 ZH DH hδ lpNorm_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) hδ1
      (fun a => smoothVectorValue_component_lpNorm_le D a)
      (fun a => by convert! smoothVectorSobolev_component_norm_le m D a using 1)
      (fun j => (smoothVectorValue_component_lpNorm_le ψ j).trans hψ)
      (fun j => by
        convert! (smoothVectorSobolev_component_norm_le m ψ j).trans
          (smoothVectorSobolevNorm_affine_le m f g t ht.1 ht.2) using 1)
    refine ⟨U, ?_, hn⟩
    filter_upwards [hbase] with x hx
    rw [hx]
    unfold smoothQuadraticPath
    rw [smoothAffineVector_eq_value]
  obtain ⟨U,hbase,hn⟩ := exists_actualSobolev_quadratic_difference_of_path_graphs
    m C hC f g (K*A*smoothBallQuadraticBudget m δ f g) hpath
  refine ⟨U,hbase,hn.trans_eq ?_⟩
  dsimp only [N]
  ring

theorem exists_smooth_vector_quadratic_composition_ball_bound (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ A : ℝ), 0 ≤ δ → δ ≤ 1 → 0 ≤ A →
      ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
        (hC : ∀ i j, ContDiff ℝ ∞ (C i j)),
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m+1 →
        ∀ x z, ‖z‖ ≤ δ → ‖vectorCoefficientWord w (C i j) (x,z)‖ ≤ A) →
      ∀ f g : Fin l → CompactScalar n,
        lpNorm (smoothVectorValue f) ∞ volume ≤ δ →
        lpNorm (smoothVectorValue g) ∞ volume ≤ δ →
      ∃ U : WholeVectorHs n r m,
        wholeVectorBase U =ᵐ[volume]
          (fun x => vectorQuadraticReaction C x (smoothVectorValue f x) -
            vectorQuadraticReaction C x (smoothVectorValue g x)) ∧
        ‖U‖ ≤ K * A * smoothBallQuadraticBudget m δ f g := by
  obtain ⟨K,hK,hs⟩ :=
    exists_smooth_scalar_quadratic_composition_ball_bound (n := n) (l := l) m
  refine ⟨(r : ℝ)*K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro δ A hδ hδ1 hA C hC hbound f g hf hg
  have he (a : Fin r) := hs δ A hδ hδ1 hA (fun i j p => C i j p a)
    (fun i j => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hC i j))
    (fun i j w hw x z hz => by
      simpa only [vectorCoefficientWord, Real.norm_eq_abs] using!
        (PiLp.norm_apply_le (vectorCoefficientWord w (C i j) (x,z)) a).trans
          (hbound i j w hw x z hz)) f g hf hg
  choose U hbase hn using he
  let V : WholeVectorHs n r m := WithLp.toLp 2 U
  refine ⟨V, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hbase] with x hx
    apply PiLp.ext
    intro a
    change wkpBaseCoordinateCLM (U a) x =
      vectorQuadraticReaction C x (smoothVectorValue f x) a -
        vectorQuadraticReaction C x (smoothVectorValue g x) a
    rw [vectorQuadraticReaction_apply,vectorQuadraticReaction_apply]
    exact hx a
  · calc
      ‖V‖ ≤ ∑ a : Fin r, ‖U a‖ := norm_wholeVectorHs_le_sum V
      _ ≤ ∑ _a : Fin r, K*A*smoothBallQuadraticBudget m δ f g :=
        Finset.sum_le_sum (fun a _ => hn a)
      _ = (r : ℝ)*K*A*smoothBallQuadraticBudget m δ f g := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring


end

end WeightedCalderon.Nonlinear
