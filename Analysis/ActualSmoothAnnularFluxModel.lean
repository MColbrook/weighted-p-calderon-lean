module
public import SmoothCompactFunctionGerm
public import FluxDerivative
/-! One genuine globally smooth vector flux model on a prescribed noncritical
compact annulus. The plateau construction adapts Boundary's actual uniform
flux remainder leaf and Root's earlier scalar germ proof, with attribution.
The returned equality is a true local germ, so ALL actual derivatives agree.
Codex AI; pinned CalderonN plateau and Mathlib smooth calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open Set Metric Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_global_smooth_flux_annulus_model
    (p d M : ℝ) (hd : 0<d) :
    ∃ g : E→E,ContDiff ℝ ∞ g ∧
      ∀ a : E,d≤‖a‖ → ‖a‖≤M → g=ᶠ[𝓝 a] flux p 1 := by
  let S : Set E := {x | x≠0}
  let A : Set E := closedBall 0 M ∩ {x | d≤‖x‖}
  have hS : IsOpen S := isOpen_ne
  have hA : IsCompact A := (isCompact_closedBall (0:E) M).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAS : A⊆S := by
    intro x hx hzero
    have h : d≤‖x‖ := hx.2
    simp only [hzero,norm_zero] at h
    linarith
  obtain ⟨η,hη,hηc,hηS,hηone⟩ :=
    CalderonN.Elliptic.exists_plateau_cutoff hS hA hAS
  let g : E→E := fun x => η x • flux p 1 x
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈S
    · exact hη.contDiffAt.smul (contDiffAt_flux p 1 x hx)
    · have hn : x∉tsupport η := fun h => hx (hηS h)
      have he : g=ᶠ[𝓝 x] fun _ => (0:E) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hn] with y hy
        simp only [g,image_eq_zero_of_notMem_tsupport hy,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨g,hg,?_⟩
  intro a ha haM
  have haA : a∈A := ⟨by simpa only [mem_closedBall,dist_zero_right] using haM,ha⟩
  exact (hηone a haA).mono (fun y hy => by simp only [g,hy,one_smul])

end WeightedCalderon
end
