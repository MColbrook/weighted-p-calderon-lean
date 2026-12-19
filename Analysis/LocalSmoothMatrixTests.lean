module

public import SmoothSymmetricMatrixLocalization
public import NativeMatrixTestRestriction

/-! Native compact tests for a genuinely LOCALLY smooth symmetric matrix.
The literal original negative divergence is proved globally smooth with compact
support by a constructed true coefficient germ extension near the test support.
The test is independent of extension choices and matches every actual smooth
coefficient extension on smaller open sets. No global smoothness assumption.
AI-author Codex AI; attributed matrix germ calculus, native
tests and the actual smooth cutoff extension are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace
open CalderonN CalderonN.Elliptic CalderonN.Elliptic.CutoffCommutator
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem matrix_Lop_congr_coefficient_germs
    (a b : Fin n → Fin n → E → ℝ) (f : E → ℝ) (x : E)
    (h : ∀ i j, a i j =ᶠ[𝓝 x] b i j) : Lop a f x = Lop b f x := by
  unfold Lop
  apply Finset.sum_congr rfl
  intro i hi
  apply pd_congr_of_eventuallyEq _ i
  have he : ∀ᶠ y in 𝓝 x, ∀ j, a i j y = b i j y :=
    Filter.eventually_all.2 (fun j => h i j)
  filter_upwards [he] with y hy
  simp only [hy]

theorem contDiff_local_matrix_negative_divergence
    (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (φ : 𝓓(S,ℝ)) : ContDiff ℝ ∞ (fun x => -Lop a φ x) := by
  obtain ⟨b,hb,_,hbg⟩ := exists_global_smooth_symmetric_matrix_germ
    (S : Set E) (tsupport (φ : E → ℝ)) S.isOpen φ.hasCompactSupport
    φ.tsupport_subset a ha hs
  have he : (fun x => -Lop a φ x) = fun x => -Lop b φ x := by
    funext x
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · exact congrArg Neg.neg (matrix_Lop_congr_coefficient_germs a b φ x
        (fun i j => (hbg x hx i j).symm))
    · simp only [Lop_eq_zero_of_not_mem_tsupport a hx,
        Lop_eq_zero_of_not_mem_tsupport b hx]
  rw [he]
  exact contDiff_matrix_negative_divergence b hb φ φ.contDiff

def localMatrixTestOperator
    (S : Opens E) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (φ : 𝓓(S,ℝ)) : 𝓓(S,ℝ) :=
  ⟨fun x => -Lop a φ x,contDiff_local_matrix_negative_divergence S a ha hs φ,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (matrix_negative_divergence_tsupport a φ),
    (matrix_negative_divergence_tsupport a φ).trans φ.tsupport_subset⟩

theorem localMatrixTestOperator_extension
    (S Ω : Opens E) (hΩS : Ω ≤ S)
    (a b : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hbg : ∀ x ∈ (Ω : Set E), ∀ i j, b i j =ᶠ[𝓝 x] a i j)
    (φ : 𝓓(Ω,ℝ)) :
    localMatrixTestOperator S a ha hs (enlargeNativeTest hΩS φ) =
      enlargeNativeTest hΩS (matrixTestOperator b hb Ω φ) := by
  ext x
  change -Lop a φ x = -Lop b φ x
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · exact congrArg Neg.neg (matrix_Lop_congr_coefficient_germs a b φ x
      (fun i j => (hbg x (φ.tsupport_subset hx) i j).symm))
  · simp only [Lop_eq_zero_of_not_mem_tsupport a hx,
      Lop_eq_zero_of_not_mem_tsupport b hx]

end WeightedCalderon.DistributionRegularity
end
