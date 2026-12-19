module

public import BoundaryChartHeightSize

/-!
# Actual original-weight capped states: uniform flat boundary height size

The source domain/weight/datum construct the physical common-center bound,
then true inverse-chart projection and genuine AE change of variables give
one radius and height constant BEFORE every positive cap and every already
chosen native affine Dirichlet state.  A second endpoint constructs the
actual smooth flattening chart from the source boundary.  No gradient C0,
normal trace, H2 state, geometric projection or comparison certificate is
assumed.  Author: Codex AI.  Reuse: attributed source
flattening charts and the proved regularization-uniform boundary barriers.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_original_weight_capped_chart_height_size {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hPe : P ∈ e.source) (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hside : ∀ x ∈ e.source,x ∈ D.carrier ↔ 0 < e x (Fin.last m))
    (hface : e P (Fin.last m)=0) :
    ∃ δ C : ℝ,0 < δ ∧ 0 < C ∧ ∀ (ε L : ℝ),0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p γ ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedFluxPair p γ ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∀ᵐ y ∂volume.restrict {y : Space (m+1) | 0 < y (Fin.last m)},
        y ∈ ball (e P) δ →
          |wkpBaseCoordinateCLM U (e.symm y)-f (e.symm y)|≤C*y (Fin.last m) := by
  obtain ⟨r,C,hr,hC,hphysical⟩ :=
    exists_actual_original_weight_uniform_capped_boundary_size D p hp γ hγ f hf P hP
  obtain ⟨δ,K,hδ,hK,hheight⟩ := actual_common_center_size_implies_chart_height_bound
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen.measurableSet e (Fin.last m)
      P hPe he hei hside hface r C hr hC.le
  refine ⟨δ,C*K,hδ,mul_pos hC hK,?_⟩
  intro ε L hε hL U H hH htrace hweak
  exact hheight (wkpBaseCoordinateCLM U) f (hphysical ε L hε hL U H hH htrace hweak)

 theorem exists_actual_source_capped_flattened_height_size {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))) :
    ∃ e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)),
      P ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x ∈ e.source,x ∈ D.carrier ↔ 0 < e x (Fin.last m)) ∧
      e P (Fin.last m)=0 ∧
      ∃ δ C : ℝ,0 < δ ∧ 0 < C ∧ ∀ (ε L : ℝ),0 < ε → 0 < L →
        ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
        U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
          (Ω := (D.carrier : Set (Space (m+1)))) →
        (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          Integrable (nativeCappedFluxPair p γ ε L U Z)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
        ∀ᵐ y ∂volume.restrict {y : Space (m+1) | 0 < y (Fin.last m)},
          y ∈ ball (e P) δ →
            |wkpBaseCoordinateCLM U (e.symm y)-f (e.symm y)|≤C*y (Fin.last m) := by
  obtain ⟨e,hPe,he,hei,hside,hface,_,_⟩ :=
    ConductivityMetric.exists_smooth_flattening_chart_of_source_boundary
      D.carrier D.smoothBoundary P hP
  exact ⟨e,hPe,he,hei,hside,hface,
    exists_actual_original_weight_capped_chart_height_size D p hp γ hγ f hf P hP
      e hPe he hei hside hface⟩

end WeightedCalderon.CriticalRegularity
