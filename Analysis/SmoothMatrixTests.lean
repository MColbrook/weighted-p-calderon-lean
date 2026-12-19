module

public import MatrixCutoffCommutator
public import Mathlib.Analysis.Distribution.Distribution

/-! Genuine compact tests for a smooth matrix differential operator, an actual
cutoff state/error, and the literal cutoff identity for a harmonic distribution.
The state and source equations remain visible; no distribution regularity or
finite-order certificate is assumed. The analytic source state will be supplied
by the separately constructed native Dirichlet inverse.
Reuse: attributed OpenAICalderon product/germ calculus, Mathlib actual native
test functions/distributions and support topology. New assembly: Codex AI
Codex AI. -/

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open Set Filter TopologicalSpace
open CalderonN CalderonN.Elliptic
open CalderonN.Elliptic.CutoffCommutator
open scoped ContDiff Topology Distributions

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem contDiff_matrix_negative_divergence
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => -Lop a b x) := by
  change ContDiff ℝ ∞ (fun x => -(∑ i : Fin n,
    pd i (fun y => ∑ j : Fin n, a i j y * pd j b y) x))
  exact (ContDiff.sum (fun i _ => contDiff_pd
    (ContDiff.sum (fun j _ => (ha i j).mul (contDiff_pd hb))))).neg

 theorem matrix_negative_divergence_tsupport
    (a : Fin n → Fin n → E → ℝ) (b : E → ℝ) :
    tsupport (fun x => -Lop a b x) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport b)
  intro x hx
  by_contra hb
  exact hx (by simp only [Lop_eq_zero_of_not_mem_tsupport a hb,neg_zero])

 def matrixTestOperator (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (Ω : Opens E)
    (φ : 𝓓(Ω,ℝ)) : 𝓓(Ω,ℝ) :=
  ⟨(fun x => -Lop a φ x),contDiff_matrix_negative_divergence a ha φ φ.contDiff,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (matrix_negative_divergence_tsupport a φ),
    (matrix_negative_divergence_tsupport a φ).trans φ.tsupport_subset⟩

 def matrixCutoffStateTest (Ω : Opens E) (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ (Ω : Set E)) (b : E → ℝ) (hb : ContDiff ℝ ∞ b) :
    𝓓(Ω,ℝ) :=
  ⟨(fun x => χ x*b x),hχ.mul hb,hχc.mul_right,
    tsupport_mul_subset_left.trans hχΩ⟩

 def matrixCutoffErrorTest (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (Ω : Opens E)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ (Ω : Set E)) (b : E → ℝ) (hb : ContDiff ℝ ∞ b) :
    𝓓(Ω,ℝ) := by
  have hs : tsupport (matrixCutoffError a χ b) ⊆ tsupport χ :=
    (matrixCutoffError_tsupport_subset_annulus a χ b ∅ isOpen_empty
      (fun x hx => hx.elim)).trans diff_subset
  exact ⟨matrixCutoffError a χ b,matrixCutoffError_contDiff a ha χ b hχ hb,
    hχc.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hχΩ⟩

 theorem harmonic_distribution_cutoff_identity
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x) (Ω : Opens E)
    (T : 𝓓'(Ω,ℝ))
    (hT : ∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ (Ω : Set E))
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) (φ : 𝓓(Ω,ℝ))
    (hsource : EqOn (fun x => -Lop a b x) (φ : E → ℝ) (tsupport χ))
    (hχφ : EqOn χ (fun _ => (1 : ℝ)) (Function.support (φ : E → ℝ))) :
    T φ = -T (matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb) := by
  have he : matrixTestOperator a ha Ω (matrixCutoffStateTest Ω χ hχ hχc hχΩ b hb) =
      φ + matrixCutoffErrorTest a ha Ω χ hχ hχc hχΩ b hb := by
    ext x
    change -Lop a (fun y => χ y*b y) x = φ x + matrixCutoffError a χ b x
    rw [matrix_negative_divergence_cutoff a ha hs χ b hχ hb x]
    have hbf : χ x * (-Lop a b x) = χ x * φ x := by
      by_cases hx : x ∈ tsupport χ
      · have hbsource : -Lop a b x = φ x := hsource hx
        rw [hbsource]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]
    rw [hbf]
    have hφ : χ x * φ x = φ x := by
      by_cases hx : x ∈ Function.support (φ : E → ℝ)
      · rw [hχφ hx,one_mul]
      · rw [Function.notMem_support.mp hx,mul_zero]
    rw [hφ]
  have h := hT (matrixCutoffStateTest Ω χ hχ hχc hχΩ b hb)
  rw [he,map_add] at h
  linarith


end WeightedCalderon.DistributionRegularity
end
