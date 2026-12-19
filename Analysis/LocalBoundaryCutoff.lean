module

public import BoundaryCollarCutoff

/-! A smooth boundary restriction needs only a local ambient representative.
The support used here is the closure of its nonzero values on the actual
boundary, rather than the ambient support of an arbitrary representative.
A genuine compact smooth collar extension is constructed from that literal
boundary support. Its physical surface multiplier has exactly the original
boundary values, with no hypothesis on the representative outside its open
smoothness neighbourhood.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev Topology
open SobolevSpace.Boundary.Geometry.SurfaceMeasure

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def physicalBoundarySupport (D : SmoothBoundedDomain (m + 1)) (η : Space (m + 1) → ℝ) :
    Set (Space (m + 1)) :=
  closure {x | x ∈ frontier (D.carrier : Set (Space (m + 1))) ∧ η x ≠ 0}

theorem physicalBoundarySupport_compact (D : SmoothBoundedDomain (m + 1)) (η : Space (m + 1) → ℝ) :
    IsCompact (physicalBoundarySupport D η) := by
  have hfrontier : IsCompact (frontier (D.carrier : Set (Space (m + 1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hfrontier.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hx => hx.1) isClosed_frontier)

theorem contDiff_compact_cutoff_mul_local
    (U : Set (Space (m + 1))) (hU : IsOpen U) (ρ η : Space (m + 1) → ℝ)
    (hρ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρU : tsupport ρ ⊆ U)
    (hη : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η U) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ρ x * η x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hρ.contDiffAt.mul (hη.contDiffAt (hU.mem_nhds hx))
  · have hxρ : x ∉ tsupport ρ := fun h => hx (hρU h)
    have heq : (fun y => ρ y * η y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_tsupport ρ |>.isOpen_compl |>.mem_nhds hxρ] with y hy
      have hρy : ρ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport ρ hn)
      simp only [hρy, zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun _ : Space (m + 1) => (0 : ℝ)) x).congr_of_eventuallyEq heq

theorem exists_regular_collar_extension_of_local_boundary_restriction
    (D : SmoothBoundedDomain (m + 1)) (O U : Set (Space (m + 1)))
    (hO : IsOpen O) (hU : IsOpen U)
    (hboundaryU : frontier (D.carrier : Set (Space (m + 1))) ⊆ U)
    (η : Space (m + 1) → ℝ)
    (hη : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) η U)
    (hsupport : physicalBoundarySupport D η ⊆ O)
    (a : Space (m + 1) → Space (m + 1)) (δ : ℝ)
    (hregular : ∀ x ∈ (D.carrier : Set (Space (m + 1))) ∩ O, δ ≤ ‖a x‖) :
    ∃ (χ : Space (m + 1) → ℝ)
      (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ O ∧ EqOn χ η (frontier (D.carrier : Set (Space (m + 1)))) ∧
      (∀ᵐ x ∂domainMeasure D.carrier, x ∈ tsupport χ → δ ≤ ‖a x‖) ∧
      ∀ F : BoundaryData D 2,
        (physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc F) : Space (m + 1) → ℝ)
          =ᵐ[surfaceMeasure (D.carrier : Set (Space (m + 1)))]
            (fun x => η x * physicalBoundaryValueTwo D F x) := by
  let K := physicalBoundarySupport D η
  have hKfrontier : K ⊆ frontier (D.carrier : Set (Space (m + 1))) :=
    closure_minimal (fun _ hx => hx.1) isClosed_frontier
  have hKOU : K ⊆ O ∩ U := fun x hx => ⟨hsupport hx, hboundaryU (hKfrontier hx)⟩
  obtain ⟨ρ, V, hρ, hρc, hρOU, hV, hKV, hVOU, hρone, hρrange⟩ :=
    Extension.exists_cutoff_one_near_compact K (O ∩ U) (physicalBoundarySupport_compact D η) (hO.inter hU) hKOU
  let χ : Space (m + 1) → ℝ := fun x => ρ x * η x
  have hχ := contDiff_compact_cutoff_mul_local U hU ρ η hρ (fun _ hx => (hρOU hx).2) hη
  have hsupp : tsupport χ ⊆ tsupport ρ := by
    apply closure_mono
    intro x hx
    change ρ x ≠ 0
    intro hz
    exact hx (by simp only [χ, hz, zero_mul])
  have hχc : HasCompactSupport χ := hρc.of_isClosed_subset (isClosed_tsupport χ) hsupp
  have heq : EqOn χ η (frontier (D.carrier : Set (Space (m + 1)))) := by
    intro x hx
    dsimp [χ]
    by_cases hηx : η x = 0
    · rw [hηx, mul_zero]
    · rw [hρone (hKV (subset_closure ⟨hx, hηx⟩)), one_mul]
  refine ⟨χ, hχ, hχc, fun x hx => (hρOU (hsupp hx)).1, heq, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hχx
    exact hregular x ⟨hx, (hρOU (hsupp hχx)).1⟩
  · intro F
    have hfrontier : ∀ᵐ x ∂surfaceMeasure (D.carrier : Set (Space (m + 1))),
        x ∈ frontier (D.carrier : Set (Space (m + 1))) := by
      simpa only [surfaceMeasure, Nat.add_sub_cancel] using
        (ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
          (s := frontier (D.carrier : Set (Space (m + 1))))) isClosed_frontier.measurableSet
    have hχformula := compactSurfaceMultiplier_apply_ae D χ hχ.continuous hχc (physicalBoundaryValueTwo D F)
    rw [physicalBoundaryCutoff_value]
    filter_upwards [hfrontier, hχformula] with x hx hχx
    exact hχx.trans (congrArg (fun z => z * physicalBoundaryValueTwo D F x) (heq hx))

end WeightedCalderon.WeakProblem

end
