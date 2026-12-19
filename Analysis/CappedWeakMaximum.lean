module

public import CappedClassicalComparison

/-!
# Actual capped weak maximum bound uniform before all regularizations

The literal canonical capped flux is odd, so negating a genuine weak
state preserves the genuine weighted equation.  Actual classical
comparison with constants gives the two true weak maximum bounds.  The
last theorem selects ONE scalar bound from the fixed continuous datum
and physical compact closure BEFORE every p>1, positive epsilon,L,
log-weight and genuine affine weak state.  No scalar bound or solution
continuity is supplied.  Boundary gradient/normal trace conclusions are
separate.
Author: Codex AI.  Reuse: actual proved classical
comparison, true trace lattice/Poincare and capped monotonicity; Mathlib
compact value bounds, integral oddness and Lp representative identities.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {n m : ℕ}

theorem cappedRegularizedFlux_neg_input {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p γ ε L : ℝ) (z : E) :
    cappedRegularizedFlux p γ ε L (-z)=-(cappedRegularizedFlux p γ ε L z) := by
  simp only [cappedRegularizedFlux,cappedGradientBase,norm_neg,smul_neg]

theorem actual_capped_native_neg_weak {Ω : Set (Space n)}
    (p ε L : ℝ) (b : Space n → ℝ) (U : WkpSpaceOn n 1 2 Ω)
    (hweak : ∀ Z : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z) (SobolevSpace.domainMeasure n Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x ∂SobolevSpace.domainMeasure n Ω)=0) :
    ∀ Z : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L (-U) Z) (SobolevSpace.domainMeasure n Ω) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L (-U) Z x ∂SobolevSpace.domainMeasure n Ω)=0 := by
  intro Z
  obtain ⟨hI,hE⟩ := hweak Z
  have hgrad : (wkpGradientCLM (-U) : Space n → Space n) =ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => -wkpGradientCLM U x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L (-U) Z
      =ᵐ[SobolevSpace.domainMeasure n Ω] fun x => -nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x := by
    filter_upwards [hgrad] with x hx
    simp only [nativeCappedFluxPair,hx,cappedRegularizedFlux_neg_input,inner_neg_left]
  refine ⟨hI.neg.congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_neg,hE,neg_zero]

theorem actual_capped_weak_upper_bound
    (D : SmoothBoundedDomain (m+1))
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : Space (m+1) → ℝ) (hb : ContDiff ℝ 1 b)
    (f : Space (m+1) → ℝ) (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (M : ℝ) (hM : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),f x ≤ M)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (hG : (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))))
    (hweak : ∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      wkpBaseCoordinateCLM U x ≤ M := by
  apply actual_capped_comparison_of_classical_supersolution D p ε L hp hε hL b hb f (fun _ => M)
    hf contDiff_const U G hG htrace hweak hM
  have hg (x : Space (m+1)) : gradient (fun _ : Space (m+1) => M) x=0 := by
    apply (InnerProductSpace.toDual ℝ (Space (m+1))).injective
    rw [toDual_gradient,map_zero]
    simp
  have hflux : (fun y : Space (m+1) => Real.exp (b y) • cappedRegularizedFlux p 1 ε L
      (gradient (fun _ : Space (m+1) => M) y))=(fun _ => 0) := by
    funext y
    rw [hg]
    simp only [cappedRegularizedFlux_zero,smul_zero]
  exact Eventually.of_forall (fun x _ => by rw [hflux];simp [Profile.euclideanDivergence])

theorem exists_uniform_actual_capped_weak_value_bound
    (D : SmoothBoundedDomain (m+1))
    (f : Space (m+1) → ℝ) (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1))))) :
    ∃ M : ℝ,1 ≤ M ∧ ∀ (p ε L : ℝ),1 < p → 0 < ε → 0 < L →
      ∀ b : Space (m+1) → ℝ,ContDiff ℝ 1 b →
      ∀ U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
        |wkpBaseCoordinateCLM U x| ≤ M := by
  obtain ⟨C,hC⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hf
  let M := max 1 C
  have hbound : ∀ x ∈ closure (D.carrier : Set (Space (m+1))),|f x| ≤ M := by
    intro x hx
    have hh : |f x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
    exact hh.trans (le_max_right _ _)
  refine ⟨M,le_max_left _ _,?_⟩
  intro p ε L hp hε hL b hb U G hG htrace hweak
  have hUp := actual_capped_weak_upper_bound D p ε L hp hε hL b hb f hf M
    (fun x hx => (le_abs_self _).trans (hbound x (frontier_subset_closure hx))) U G hG htrace hweak
  have hGn : (wkpBaseCoordinateCLM (-G) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => -f x := by
    rw [map_neg]
    exact (Lp.coeFn_neg _).trans (hG.fun_comp Neg.neg)
  have htraceN : -U-(-G) ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))) := by
    rw [show -U-(-G)=-(U-G) by abel]
    exact (wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space (m+1))))).neg_mem htrace
  have hDown := actual_capped_weak_upper_bound D p ε L hp hε hL b hb (fun x => -f x) hf.neg M
    (fun x hx => (neg_le_abs _).trans (hbound x (frontier_subset_closure hx))) (-U) (-G) hGn htraceN
    (actual_capped_native_neg_weak p ε L b U hweak)
  have hBaseN : (wkpBaseCoordinateCLM (-U) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => -wkpBaseCoordinateCLM U x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [hUp,hDown,hBaseN] with x hu hd hn
  exact abs_le.mpr ⟨by linarith [hn ▸ hd],hu⟩

end WeightedCalderon.CriticalRegularity
