module

public import EuclideanPoleCutoffs
public import SupportedSmoothExtension
public import ContinuousTestSeparation

/-! Positivity of an actually smooth function from all its pairings with
nonnegative compact smooth Euclidean tests. A negative value produces an
actual nonnegative bump in the open negative region. The genuine compact
product has strictly negative integral, contradicting the tested inequality.
No positivity or extension certificate is assumed. Codex AI;
reuses Mathlib bump functions, compact smooth zero-germ gluing and integral
positivity. Dimension two and every positive Euclidean dimension are retained. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped Topology

 theorem smooth_nonnegative_of_nonnegative_compact_test_pairings {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (U : Set (Space n)) (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Space n))) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (htest : ∀ φ : SmoothTest (⟨U,hU⟩ : TopologicalSpace.Opens (Space n)),
      (∀ x ∈ U, 0 ≤ φ x) → 0 ≤ ∫ x, f x * φ x ∂domainMeasure Ω) :
    ∀ x ∈ U, 0 ≤ f x := by
  intro q hq
  by_contra hn
  have hneg : f q < 0 := lt_of_not_ge hn
  let A : Set (Space n) := U ∩ f ⁻¹' Iio 0
  have hA : IsOpen A := hf.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hqA : q ∈ A := ⟨hq,hneg⟩
  obtain ⟨χ,hχ,hχc,hχA,hχrange,hχone,hχsmall,hχzero⟩ :=
    exists_euclidean_pole_cutoffs A hA q hqA
  let φ : SmoothTest (⟨U,hU⟩ : TopologicalSpace.Opens (Space n)) :=
    ⟨χ 0,hχ 0,hχc 0,(hχA 0).trans inter_subset_left⟩
  have hφnonneg (x : Space n) : 0 ≤ φ x := (hχrange 0 x).1
  let b : Space n → ℝ := fun x => -(f x * φ x)
  have hz (x : Space n) (hx : x ∉ tsupport (φ : Space n → ℝ)) : b x = 0 := by
    dsimp [b]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,neg_zero]
  obtain ⟨hb,hbc⟩ := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    U (tsupport (φ : Space n → ℝ)) hU φ.hasCompactSupport φ.tsupport_subset b
    ((hf.mul φ.contDiff.contDiffOn).neg) hz
  have hbnonneg : 0 ≤ b := by
    intro x
    by_cases hx : x ∈ tsupport (φ : Space n → ℝ)
    · have hfx : f x < 0 := (hχA 0 hx).2
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hfx.le (hφnonneg x))
    · exact (hz x hx).ge
  have hφq : φ q = 1 := (hχone 0).self_of_nhds
  have hbq : b q ≠ 0 := by
    dsimp [b]
    rw [hφq,mul_one]
    exact neg_ne_zero.mpr hneg.ne
  have hpos : 0 < ∫ x, b x :=
    hb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hbc hbnonneg hbq
  have heq : (∫ x, f x * φ x ∂domainMeasure Ω) = -(∫ x, b x) := by
    have he : (∫ x, f x * φ x ∂domainMeasure Ω) = ∫ x, f x * φ x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport (φ : Space n → ℝ) :=
        fun ht => hx (hUΩ (φ.tsupport_subset ht))
      rw [image_eq_zero_of_notMem_tsupport hxφ,mul_zero]
    rw [he]
    have hbint : (∫ x, b x) = -(∫ x, f x * φ x) := integral_neg _
    linarith
  have hnonneg := htest φ (fun x _ => hφnonneg x)
  rw [heq] at hnonneg
  linarith

end WeightedCalderon.GreenSource
end
