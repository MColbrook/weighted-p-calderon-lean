module

public import MatrixSmoothSourceCutoffState

/-! A genuinely locally smooth symmetric real matrix has a CONSTRUCTED globally
smooth symmetric extension agreeing as a true germ near any chosen compact
subset. Only a proved compact plateau and zero germs are used. No global
ellipticity or analytic regularity is inserted. AI-author Codex
Codex AI; CalderonN plateau/product and Mathlib calculus reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_global_smooth_symmetric_matrix_germ
    (S K : Set E) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) S)
    (hs : ∀ i j x, x ∈ S → a i j x = a j i x) :
    ∃ b : Fin n → Fin n → E → ℝ,
      (∀ i j, ContDiff ℝ ∞ (b i j)) ∧
      (∀ i j x, b i j x = b j i x) ∧
      (∀ x ∈ K, ∀ i j, b i j =ᶠ[𝓝 x] a i j) := by
  obtain ⟨η,hη,hηc,hηS,hηone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff hS hK hKS
  let b : Fin n → Fin n → E → ℝ := fun i j x => η x*a i j x
  refine ⟨b,?_,?_,?_⟩
  · intro i j
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ S
    · exact hη.contDiffAt.mul ((ha i j).contDiffAt (hS.mem_nhds hx))
    · have hnot : x ∉ tsupport η := fun h => hx (hηS h)
      have he : (fun y => η y*a i j y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x)
        |>.congr_of_eventuallyEq he
  · intro i j x
    by_cases hx : x ∈ S
    · change η x*a i j x = η x*a j i x
      rw [hs i j x hx]
    · have hzero : η x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hηS h))
      simp only [b,hzero,zero_mul]
  · intro x hx i j
    exact (hηone x hx).mono (fun y hy => by simp only [b,hy,one_mul])

end WeightedCalderon.DistributionRegularity
end
