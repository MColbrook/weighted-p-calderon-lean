module

public import CompactTensorEllipticity
public import GeometricBoundary
public import PDE.Elliptic.Regularity.Global.ClassicalSmoothBoundaryData
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Classical all-order boundary data for the genuinely constructed smooth SPD
collar extension. Compactness derives uniform continuity of every actual
derivative; original smooth defining functions derive every finite graph order;
compact positivity derives the actual lower ellipticity constant.
No coefficient/boundary data or solution-regularity certificate is supplied.
This concerns a genuinely smooth tensor, not DJ(Du) with merely continuous Du.
Author: Codex AI. Reuses pinned Apache-2.0 PDEAtlas
ContDiffUpToBoundary, actual source geometry and Mathlib Heine-Cantor;
the compact positivity proof retains its pinned BSD-3-Clause attribution. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.ConductivityMetric

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem global_smooth_contDiffUpToBoundary
    {n : ℕ} {Ω : Set (Space n)} (hΩb : Bornology.IsBounded Ω)
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiffUpToBoundary k f Ω := by
  refine ⟨(hf.of_le (by simp)).contDiffOn,fun α _hα => ?_⟩
  have hc : Continuous (PDE.iteratedPartialDeriv α f) :=
    (PDE.contDiff_top_iteratedPartialDeriv hf α).continuous
  exact (hΩb.isCompact_closure.uniformContinuousOn_of_continuous
    hc.continuousOn).mono subset_closure

theorem source_domain_all_order_graph_boundary
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) :
    ∀ k : ℕ, SobolevSpace.Boundary.HasContDiffGraphBoundary k
      (D.carrier : Set (Space (m+1))) := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  intro k
  exact D.smoothBoundary.hasContDiffGraphBoundary.of_le le_top

theorem global_smoothSPD_classical_boundary_data
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G) :
    ∃ α : ℝ, 0 < α ∧
      (∀ x ∈ (D.carrier : Set (Space (m+1))), MatrixEllipticLowerBound (G x) α) ∧
      ∀ k : ℕ, ∀ i j : Fin (m+1),
        ContDiffUpToBoundary k (fun x => G x i j)
          (D.carrier : Set (Space (m+1))) := by
  obtain ⟨α,hα,hbound⟩ := exists_uniform_lower_of_global_smoothSPD_on_compact
    (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure G hG
  refine ⟨α,hα,fun x hx => hbound x (subset_closure hx),?_⟩
  intro k i j
  exact global_smooth_contDiffUpToBoundary D.bounded
    (contDiffOn_univ.mp (hG.1 i j)) k

theorem exists_global_smoothSPD_collar_boundary_data
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (K U : Set (Space (m+1))) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric U g) :
    ∃ (V : Set (Space (m+1))) (G : CalderonN.MetricField (m+1)) (α : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ CalderonN.SmoothMetric univ G ∧ EqOn G g V ∧
      0 < α ∧
      (∀ x ∈ (D.carrier : Set (Space (m+1))), MatrixEllipticLowerBound (G x) α) ∧
      (∀ k : ℕ, SobolevSpace.Boundary.HasContDiffGraphBoundary k
        (D.carrier : Set (Space (m+1)))) ∧
      ∀ k : ℕ, ∀ i j : Fin (m+1),
        ContDiffUpToBoundary k (fun x => G x i j)
          (D.carrier : Set (Space (m+1))) := by
  obtain ⟨V,G,hV,hKV,hVU,hG,heq⟩ :=
    exists_global_smoothSPD_near_compact K U hK hU hKU g hg
  obtain ⟨α,hα,hbound,hdata⟩ := global_smoothSPD_classical_boundary_data D G hG
  exact ⟨V,G,α,hV,hKV,hVU,hG,heq,hα,hbound,source_domain_all_order_graph_boundary D,hdata⟩

end WeightedCalderon.ConductivityMetric
end
