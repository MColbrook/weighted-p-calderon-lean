module

public import CappedUniformBoundarySize
public import LocalWeightApproximation

/-!
# Original local positive weight: actual uniform common-center boundary size

The source's genuine smooth-positive-near-closure weight constructs a
compact smooth logarithmic extension, agreeing on a whole neighborhood of
the compact closure.  Literal AE coefficient equality transports the
actual original-weight capped weak equation for ANY given affine native
state, including already chosen approximation sequences.  The source
constructor then supplies one real radius and size constant before all
positive caps/unknowns and ONE AE set carrying every nearby boundary
center.  No global log-weight, state continuity, geometry or estimate
certificate is supplied.
Author: Codex AI.  Reuse: actual compact logarithmic
source extension and proved source-derived common-center capped barriers.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_original_weight_uniform_capped_boundary_size {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1)))) :
    ∃ r C : ℝ,0 < r ∧ 0 < C ∧ ∀ (ε L : ℝ),0 < ε → 0 < L →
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
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        ∀ Q ∈ frontier (D.carrier : Set (Space (m+1))) ∩ ball P r,
          dist x Q < r → |wkpBaseCoordinateCLM U x-f x| ≤ C*dist x Q := by
  obtain ⟨b,V,hb,_,hV,hclV,heq⟩ := Profile.exists_smoothPositiveWeight_compact_log_extension D.carrier γ hγ
    (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure (subset_refl _)
  obtain ⟨r,C,hr,hC,hbound⟩ := exists_actual_uniform_capped_common_center_boundary_size D p hp f b hf hb P hP
  refine ⟨r,C,hr,hC,?_⟩
  intro ε L hε hL U H hH htrace hweak
  apply hbound ε L hε hL U H hH htrace
  have hweight : (fun x => Real.exp (b x)) =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] γ := by
    filter_upwards [ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hx
    exact heq x (hclV (subset_closure hx))
  intro Z
  have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] nativeCappedFluxPair p γ ε L U Z := by
    filter_upwards [hweight] with x hx
    simp only [nativeCappedFluxPair,hx]
  exact ⟨(hweak Z).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hweak Z).2⟩

end WeightedCalderon.CriticalRegularity
