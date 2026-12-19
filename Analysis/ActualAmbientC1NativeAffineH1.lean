module
public import GeometricTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ContinuousRepresentative
public import PDE.Spaces.Sobolev.Calculus.Differentiation.LocalSobolev
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative
/-! Genuine native affine H1 graphs from actual ambient C1 boundary data.
Both value and gradient graphs are constructed from classical-to-weak
differentiation on the bounded domain. Actual continuous trace compatibility
and the proved zero kernel construct H10, for the same scalar difference.
Reuse: PDEAtlas Team Apache-2.0 native Sobolev construction and trace theorem,
and Mathlib Lp identities. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem SobolevSpace.Trace.C1
open SobolevSpace.Approximation.UpToBoundary SobolevSpace.Boundary
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_actual_native_H1_affine_graph_of_ambient_C1_boundary_values {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (F f0 : Space (m+1) → ℝ) (hF : ContDiff ℝ 1 F) (hf0 : ContDiff ℝ 1 f0)
    (hBoundary : EqOn F f0 (frontier (D.carrier : Set (Space (m+1))))) :
    ∃ U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM U : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] F ∧
      (wkpGradientCLM U : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure (m+1) D.carrier] gradient F ∧
      (wkpBaseCoordinateCLM G : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] f0 ∧
      (wkpGradientCLM G : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure (m+1) D.carrier] gradient f0 ∧
      U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  letI := D.geometricAtlas
  have hF1 : ContDiffOn ℝ (1 : ℕ) F Set.univ := hF.contDiffOn
  have hf01 : ContDiffOn ℝ (1 : ℕ) f0 Set.univ := hf0.contDiffOn
  obtain ⟨U,hU⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ hF1 (2 : ENNReal)
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded.isCompact_closure (subset_univ _)
  obtain ⟨G,hG⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ hf01 (2 : ENNReal)
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded.isCompact_closure (subset_univ _)
  have hUG : (wkpGradientCLM U : Space (m+1) → Space (m+1))
      =ᵐ[domainMeasure (m+1) D.carrier] gradient F :=
    wkpGradientCLM_ae_eq_gradient_of_contDiffOn D.carrier.isOpen U hF.contDiffOn hU
  have hGG : (wkpGradientCLM G : Space (m+1) → Space (m+1))
      =ᵐ[domainMeasure (m+1) D.carrier] gradient f0 :=
    wkpGradientCLM_ae_eq_gradient_of_contDiffOn D.carrier.isOpen G hf0.contDiffOn hG
  have hBase : baseRepresentative (U-G) =ᵐ[domainMeasure (m+1) D.carrier] (fun x => F x-f0 x) := by
    change (wkpBaseCoordinateCLM (U-G) : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM U) (wkpBaseCoordinateCLM G),hU,hG]
      with x hx hu hg
    change wkpBaseCoordinateCLM U x = F x at hu
    change wkpBaseCoordinateCLM G x = f0 x at hg
    simp only [hx,Pi.sub_apply,hu,hg]
  obtain ⟨P⟩ := exists_inwardPartition D.carrier.isOpen D.bounded
    (hasC1Boundary_of_local_graph D.hasC1GraphBoundary)
  have hTrace := trace_eq_ae_of_continuousOn P (U-G)
    (hF.continuous.sub hf0.continuous).continuousOn hBase
  have hZero : trace (U-G) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hTrace,ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure m)
      isClosed_frontier.measurableSet] with x hx hxb
    exact hx.trans (sub_eq_zero.mpr (hBoundary hxb))
  exact ⟨U,G,hU,hUG,hG,hGG,(trace_eq_zero_iff_mem_H10 (U-G)).mp hZero⟩

end WeightedCalderon.CriticalRegularity
