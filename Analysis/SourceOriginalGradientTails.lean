module

public import SourceUniformGradientTails
public import TailDatumTransfer
public import SourceInwardPartition
public import NativeSmoothDatumShift
public import PDE.Analysis.Calculus.Gradient

/-! Source-only genuine global signed tails of the ORIGINAL capped weak gradient.
Actual smooth datum H2 and the compact classical datum-gradient bound are
constructed. The true native trace order ideal transfers the previously
proved affine tails to original-gradient tails at a level increased ONLY by
that datum cap. ONE level precedes every epsilon,L/chosen weak state, and
actual H2 of the SAME original U is a conclusion. No bound on the unknown
gradient, H2/test-admissibility/partition certificate, or continuity is assumed.
Reuse attributed actual smooth datum/weak uniqueness, compact bounds, native
trace order ideal and all-atlas source tail proofs. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_source_uniform_original_signed_gradient_tails {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))),
      (∀ a,ContDiff ℝ ∞ (A.chart a)) ∧ (∀ a,ContDiff ℝ ∞ (A.chart a).symm) ∧
      ∃ K : ℝ,0 < K ∧ ∀ ε L : ℝ,0 < ε → 0 < L →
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
      ∃ W : WkpSpaceOn (m+1) 2 2 (D.carrier : Set (Space (m+1))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ∀ i : Fin (m+1),
          actualPhysicalUpperTail A K (partialDerivCLM i W) ∈
            (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule ∧
          actualPhysicalUpperTail A K (-partialDerivCLM i W) ∈
            (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).toSubmodule := by
  obtain ⟨A,hA,hAi,k,hk,hbuild⟩ :=
    exists_actual_source_uniform_global_signed_gradient_tails D p hp γ hγ f hf
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  obtain ⟨P⟩ := exists_actual_source_inwardPartition D
  have hgrad : Continuous (gradient f) :=
    PDE.Analysis.continuous_gradient_of_contDiff (hf.of_le (by simp))
  obtain ⟨N0,hN0⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hgrad.continuousOn
  let N : ℝ := 1+|N0|
  have hN : 0 < N := by dsimp [N];positivity
  have hDatum (x : Space (m+1)) (hx : x ∈ D.carrier) (i : Fin (m+1)) :
      |gradient f x i|≤N := by
    have hcomp : |gradient f x i|≤‖gradient f x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f x) i
    have hbound := hN0 x (subset_closure hx)
    have hlast : N0≤N := by dsimp [N];linarith [le_abs_self N0]
    exact hcomp.trans (hbound.trans hlast)
  refine ⟨A,hA,hAi,k+N,add_pos hk hN,?_⟩
  intro ε L hε hL U H hH htrace hweak
  obtain ⟨W0,hLow,hTails⟩ := hbuild ε L hε hL U H hH htrace hweak
  obtain ⟨G,hG,hGrad,hHess⟩ := exists_actual_H2_datum_of_smooth_native_value
    D.carrier.isOpen D.bounded f hf H hH
  have hGcap : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i : Fin (m+1),|baseRepresentative (partialDerivCLM i G) x|≤N := by
    filter_upwards [hGrad,wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) G),
      ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hg hrow hx i
    have hb : wkpBaseCoordinateCLM (partialDerivCLM i G) x=gradient f x i := by
      rw [native_first_field_base_eq_lower_coordinate]
      exact (hrow i).symm.trans (congrArg (fun q : Space (m+1) => q i) hg)
    change |wkpBaseCoordinateCLM (partialDerivCLM i G) x|≤N
    rw [hb]
    exact hDatum x hx i
  refine ⟨W0+G,?_,actual_signed_tail_H10_of_H2_add_bounded_datum A P W0 G k N hGcap hTails⟩
  rw [map_add,hLow,hG,sub_add_cancel]

end WeightedCalderon.CriticalRegularity
