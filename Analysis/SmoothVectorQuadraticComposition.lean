module

public import SmoothScalarQuadraticComposition

/-!
# Actual Euclidean vector output for the smooth quadratic composition estimate

Vector mixed coordinate derivatives are the Euclidean vector of the
actual scalar component derivatives. The remainder itself is the literal
sum of z_i*z_j times the vector coefficient. Its output Sobolev norm is
the genuine Hilbert product of scalar weak-derivative graph spaces.
No output component or tensor term is omitted.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions Interval

noncomputable section

variable {n l r : ℕ} [NeZero n]

abbrev WholeVectorHs (n r m : ℕ) :=
  WithLp (2 : ℝ≥0∞) (Fin r → WkpSpaceOn n m 2 univ)

def wholeVectorBase {m : ℕ} (U : WholeVectorHs n r m) (x : ℝ^n) : ℝ^r :=
  WithLp.toLp 2 (fun a => wkpBaseCoordinateCLM (U.ofLp a) x)

def vectorCoefficientWord (w : List (Fin n ⊕ Fin l))
    (C : (ℝ^n) × (ℝ^l) → ℝ^r) (p : (ℝ^n) × (ℝ^l)) : ℝ^r :=
  WithLp.toLp 2 (fun a => coefficientWord w (fun q => C q a) p)

def vectorQuadraticReaction
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (Y : ℝ^n) (z : ℝ^l) : ℝ^r :=
  ∑ i, ∑ j, (z i * z j) • C i j (Y,z)

theorem vectorQuadraticReaction_apply
    (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
    (Y : ℝ^n) (z : ℝ^l) (a : Fin r) :
    vectorQuadraticReaction C Y z a =
      quadraticScalarReaction (fun i j p => C i j p a) Y z := by
  change (EuclideanSpace.proj (𝕜 := ℝ) a)
    (∑ i, ∑ j, (z i * z j) • C i j (Y,z)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem norm_wholeVectorHs_le_sum {m : ℕ} (U : WholeVectorHs n r m) :
    ‖U‖ ≤ ∑ a : Fin r, ‖U.ofLp a‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hs : (∑ a : Fin r, ‖U.ofLp a‖ ^ 2) ≤ (∑ a : Fin r, ‖U.ofLp a‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  exact (Real.sqrt_le_sqrt hs).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

theorem exists_smooth_vector_quadratic_composition_bound (m : ℕ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ^r)
      (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
      (f g : Fin l → CompactScalar n) (A : ℝ), 0 ≤ A →
      lpNorm (smoothVectorValue f) ∞ volume + lpNorm (smoothVectorValue g) ∞ volume ≤ 1 →
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m + 1 →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
          ‖vectorCoefficientWord w (C i j) (x,smoothAffineVector f g (x,t))‖ ≤ A) →
      ∃ U : WholeVectorHs n r m,
        wholeVectorBase U =ᵐ[volume]
          (fun x => vectorQuadraticReaction C x (smoothVectorValue f x) -
            vectorQuadraticReaction C x (smoothVectorValue g x)) ∧
        ‖U‖ ≤ K₀ * A * smoothQuadraticBudget m f g := by
  obtain ⟨K,hK,hscalar⟩ := exists_smooth_scalar_quadratic_composition_bound (n := n) (l := l) m
  refine ⟨(r : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro C hC f g A hA hsmall hcoeff
  have hex (a : Fin r) := hscalar (fun i j p => C i j p a)
    (fun i j => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hC i j))
    f g A hA hsmall (fun i j w hw t ht x => by
      have hb := PiLp.norm_apply_le
        (vectorCoefficientWord w (C i j) (x,smoothAffineVector f g (x,t))) a
      simpa only [vectorCoefficientWord, Real.norm_eq_abs] using!
        hb.trans (hcoeff i j w hw t ht x))
  choose U hbase hnorm using hex
  let V : WholeVectorHs n r m := WithLp.toLp 2 U
  refine ⟨V, ?_, ?_⟩
  · have hall : ∀ᵐ x ∂volume, ∀ a : Fin r,
        wkpBaseCoordinateCLM (U a) x =
          quadraticScalarReaction (fun i j p => C i j p a) x (smoothVectorValue f x) -
            quadraticScalarReaction (fun i j p => C i j p a) x (smoothVectorValue g x) :=
      ae_all_iff.mpr hbase
    filter_upwards [hall] with x hx
    apply PiLp.ext
    intro a
    change wkpBaseCoordinateCLM (U a) x =
      vectorQuadraticReaction C x (smoothVectorValue f x) a -
        vectorQuadraticReaction C x (smoothVectorValue g x) a
    rw [vectorQuadraticReaction_apply, vectorQuadraticReaction_apply]
    exact hx a
  · calc
      ‖V‖ ≤ ∑ a : Fin r, ‖U a‖ := norm_wholeVectorHs_le_sum V
      _ ≤ ∑ _a : Fin r, K * A * smoothQuadraticBudget m f g :=
        Finset.sum_le_sum (fun a _ => hnorm a)
      _ = (r : ℝ) * K * A * smoothQuadraticBudget m f g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring


end

end WeightedCalderon.Nonlinear
