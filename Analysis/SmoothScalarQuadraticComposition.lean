module

public import SmoothQuadraticIntegration

/-!
# The complete smooth scalar quadratic composition bound on its actual range

Input L-infinity norms use Euclidean vector length. Input Sobolev norms
are the actual Hilbert vector Sobolev norms. The entire tensor array,
difference and affine path are constructed from genuine compact tests.
The coefficient derivative caps are needed only on the used path.
Local coefficient extension and nonsmooth density remain separate.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Distributions Interval

noncomputable section

variable {n l : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def smoothQuadraticBudget (m : ℕ) (f g : Fin l → CompactScalar n) : ℝ :=
  (lpNorm (smoothVectorValue f) ∞ volume + lpNorm (smoothVectorValue g) ∞ volume) *
      smoothVectorSobolevNorm m (f - g) +
    (smoothVectorSobolevNorm m f + smoothVectorSobolevNorm m g) *
      lpNorm (smoothVectorValue (f - g)) ∞ volume

set_option maxHeartbeats 800000 in
theorem exists_smooth_scalar_quadratic_composition_bound (m : ℕ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
      (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
      (f g : Fin l → CompactScalar n) (A : ℝ), 0 ≤ A →
      lpNorm (smoothVectorValue f) ∞ volume + lpNorm (smoothVectorValue g) ∞ volume ≤ 1 →
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m + 1 →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
          |coefficientWord w (C i j) (x,smoothAffineVector f g (x,t))| ≤ A) →
      ∃ U : WkpSpaceOn n m 2 univ,
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
          (fun x => quadraticScalarReaction C x (smoothVectorValue f x) -
            quadraticScalarReaction C x (smoothVectorValue g x)) ∧
        ‖U‖ ≤ K₀ * A * smoothQuadraticBudget m f g := by
  obtain ⟨K,hK,hdir⟩ := exists_quadraticDirectional_sobolev_bound (n := n) (l := l) m
  let N : ℝ := Fintype.card (DerivIndex n m)
  refine ⟨N * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro C hC f g A hA hsmall hcoeff
  let D := f - g
  let Z := lpNorm (smoothVectorValue f) ∞ volume + lpNorm (smoothVectorValue g) ∞ volume
  let D0 := lpNorm (smoothVectorValue D) ∞ volume
  let ZH := smoothVectorSobolevNorm m f + smoothVectorSobolevNorm m g
  let DH := smoothVectorSobolevNorm m D
  have hZ : 0 ≤ Z := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hD0 : 0 ≤ D0 := lpNorm_nonneg
  have hZH : 0 ≤ ZH := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDH : 0 ≤ DH := norm_nonneg _
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ U : WkpSpaceOn n m 2 univ,
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
          (fun x => smoothQuadraticPath C f g (x,t)) ∧
        ‖U‖ ≤ K * A * smoothQuadraticBudget m f g := by
    let ψ := (1 - t) • g + t • f
    have hc : ∀ j, HasCompactSupport
        (substitutionFactorInput (smoothVectorValue ψ)
          (fun a Y => smoothVectorValue D Y a) j) := by
      rintro (j | j)
      · exact (ψ j).hasCompactSupport
      · exact (D j).hasCompactSupport
    obtain ⟨U,hbase,hn⟩ := hdir C hC (smoothVectorValue ψ)
      (smoothVectorValue_contDiff ψ) (smoothVectorValue D)
      (fun a => (D a).contDiff) hc A hA
      (fun i j w hw x => by
        simpa only [smoothAffineVector_eq_value] using hcoeff i j w hw t ht x)
      Z D0 ZH DH hZ hD0 hZH hDH hsmall
      (fun a => smoothVectorValue_component_lpNorm_le D a)
      (fun a => by
        convert! smoothVectorSobolev_component_norm_le m D a using 1)
      (fun j => (smoothVectorValue_component_lpNorm_le ψ j).trans
        (smoothVectorValue_lpNorm_affine_le f g t ht.1 ht.2))
      (fun j => by
        convert! (smoothVectorSobolev_component_norm_le m ψ j).trans
          (smoothVectorSobolevNorm_affine_le m f g t ht.1 ht.2) using 1)
    refine ⟨U, ?_, hn⟩
    filter_upwards [hbase] with x hx
    rw [hx]
    unfold smoothQuadraticPath
    rw [smoothAffineVector_eq_value]
  obtain ⟨U,hbase,hn⟩ := exists_actualSobolev_quadratic_difference_of_path_graphs
    m C hC f g (K * A * smoothQuadraticBudget m f g) hpath
  refine ⟨U,hbase,hn.trans_eq ?_⟩
  dsimp only [N]
  ring


end

end WeightedCalderon.Nonlinear
