module

public import SmoothSymmetricMatrixLocalization

/-! A genuinely locally smooth scalar function has an actual global compact
smooth test agreeing as a true germ near any chosen compact subset. The cutoff
and zero-germ proof construct it; no global extension is supplied.
Codex AI, adapting the attributed coefficient-germ proof with
Mathlib test/support calculus and CalderonN plateau (existing notices). -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_global_compact_smooth_function_germ
    (S K : Set E) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (g : E → ℝ) (hg : ContDiffOn ℝ ∞ g S) :
    ∃ φ : 𝓓((⊤ : Opens E),ℝ), ∀ x ∈ K,
      (φ : E → ℝ) =ᶠ[𝓝 x] g := by
  obtain ⟨η,hη,hηc,hηS,hηone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff hS hK hKS
  let b : E → ℝ := fun x => η x*g x
  have hb : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ S
    · exact hη.contDiffAt.mul (hg.contDiffAt (hS.mem_nhds hx))
    · have hnot : x ∉ tsupport η := fun h => hx (hηS h)
      have he : b =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        change η y*g y = 0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x)
        |>.congr_of_eventuallyEq he
  have hbs : tsupport b ⊆ tsupport η := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hout
    exact hx (by
      change η x*g x = 0
      rw [image_eq_zero_of_notMem_tsupport hout,zero_mul])
  let φ : 𝓓((⊤ : Opens E),ℝ) :=
    ⟨b,hb,hηc.of_isClosed_subset (isClosed_tsupport _) hbs,Set.subset_univ _⟩
  refine ⟨φ,?_⟩
  intro x hx
  exact (hηone x hx).mono (fun y hy => by
    change η y*g y = g y
    rw [hy,one_mul])

end WeightedCalderon.DistributionRegularity
end
