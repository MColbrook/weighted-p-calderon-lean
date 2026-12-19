module

public import CompactTensorExtension
public import Proof.CalderonN.CompactEllipticity
public import PDE.Elliptic.Regularity.Boundary.CoefficientGeometry

/-! Actual uniform ellipticity on compact physical closures follows from the
CONSTRUCTED global smooth SPD tensor. The positive lower constant is derived
by pinned compact positivity; it is not supplied as an extension certificate.
All positive dimensions, including two, are retained.
Attribution: pinned BSD-3-Clause OpenAICalderon CompactEllipticity and Apache-2.0
PDEAtlas principal-energy definitions. New interface: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.ConductivityMetric

open Set
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} [NeZero n]

theorem exists_uniform_lower_of_global_smoothSPD_on_compact
    (K : Set (CalderonN.X n)) (hK : IsCompact K)
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, MatrixEllipticLowerBound (G x) α := by
  obtain ⟨α,hα,hbound⟩ := CalderonN.Elliptic.lower_ellipticity_on_compact
    (a := fun i j x => G x i j)
    (fun i j => continuousOn_univ.mp ((hG.1 i j).continuousOn))
    hK (fun x _ => hG.2 x (mem_univ x))
  refine ⟨α,hα,fun x hx ξ => ?_⟩
  have h := hbound x hx ξ
  change α * (ξ ⬝ᵥ ξ) ≤ principalEnergy (G x) ξ
  calc
    α * (ξ ⬝ᵥ ξ) = α * (∑ i, ξ i ^ 2) := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, ∑ j, ξ i * G x i j * ξ j := h
    _ = principalEnergy (G x) ξ := by
      unfold principalEnergy
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

theorem exists_global_smoothSPD_near_compact_with_lower
    (K U L : Set (CalderonN.X n))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hL : IsCompact L)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g) :
    ∃ (V : Set (CalderonN.X n)) (G : CalderonN.MetricField n) (α : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ CalderonN.SmoothMetric univ G ∧
        EqOn G g V ∧ 0 < α ∧ ∀ x ∈ L, MatrixEllipticLowerBound (G x) α := by
  obtain ⟨V,G,hV,hKV,hVU,hG,heq⟩ :=
    exists_global_smoothSPD_near_compact K U hK hU hKU g hg
  obtain ⟨α,hα,hbound⟩ := exists_uniform_lower_of_global_smoothSPD_on_compact L hL G hG
  exact ⟨V,G,α,hV,hKV,hVU,hG,heq,hα,hbound⟩

end WeightedCalderon.ConductivityMetric
end
