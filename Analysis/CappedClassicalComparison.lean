module

public import NativeComparisonTrace
public import NativeClassicalSupersolution
public import CappedWeightedWeak

/-!
# Genuine capped weak/classical supersolution comparison from source trace data

The actual classical C2 comparison value constructs its native H1 graph.
True affine Dirichlet trace order constructs the actual positive-part H10
test.  Actual C1-flux integration by parts supplies the supersolution
inequality from the literal classical divergence sign on that positive
set.  The genuine all-H10 capped weak equation and actual monotonicity
then prove almost-everywhere order.  No comparison theorem, admissible
truncation, weak supersolution or continuous unknown is supplied.
Author: Codex AI.  Reuse: actual native trace lattice,
positive-part comparison, classical flux pairing, smooth-to-Sobolev graph
construction, PDEAtlas Team Apache-2.0 and Mathlib integral calculus.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {m : ℕ}

theorem actual_capped_comparison_of_classical_supersolution
    (D : SmoothBoundedDomain (m+1))
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : Space (m+1) → ℝ) (hb : ContDiff ℝ 1 b)
    (f v : Space (m+1) → ℝ)
    (hf : ContinuousOn f (closure (D.carrier : Set (Space (m+1)))))
    (hv : ContDiff ℝ 2 v)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (hG : (wkpBaseCoordinateCLM G : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1)))))
    (hweak : ∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
      (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0)
    (horder : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),f x ≤ v x)
    (hSign : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      v x < wkpBaseCoordinateCLM U x → Profile.euclideanDivergence
        (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient v y)) x ≤ 0) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      wkpBaseCoordinateCLM U x ≤ v x := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI := D.geometricAtlas
  obtain ⟨V,hV⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ
    ((hv.of_le (by norm_num) : ContDiff ℝ (1 : ℕ) v).contDiffOn)
    (2 : ENNReal) (D.carrier : Set (Space (m+1))) D.carrier.isOpen D.bounded.isCompact_closure (subset_univ _)
  have hVal : (wkpBaseCoordinateCLM V : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] v := hV
  have hGrad : (wkpGradientCLM V : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] gradient v :=
    wkpGradientCLM_ae_eq_gradient_of_contDiffOn D.carrier.isOpen V
      ((hv.of_le (by norm_num) : ContDiff ℝ (1 : ℕ) v).contDiffOn) hVal
  have hZtrace := nativeComparisonPositiveState_mem_H10_of_smooth_affine_trace D U G V f v hf
    hv.continuous.continuousOn hG hVal htrace horder
  let Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))) :=
    ⟨nativeComparisonPositiveState U V,hZtrace⟩
  have hZbase : (wkpBaseCoordinateCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => max (wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM V x) 0 :=
    nativeComparisonPositiveState_base_ae U V
  have hZnonneg : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      0 ≤ wkpBaseCoordinateCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x := by
    filter_upwards [hZbase] with x hx
    rw [hx]
    exact le_max_right _ _
  have hSignZ : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      0 < wkpBaseCoordinateCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x →
        Profile.euclideanDivergence (fun y => Real.exp (b y) • cappedRegularizedFlux p 1 ε L (gradient v y)) x ≤ 0 := by
    filter_upwards [hZbase,hVal,hSign] with x hz hv hs hpos
    rw [hz,hv] at hpos
    exact hs (sub_pos.mp ((lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)))
  obtain ⟨hiV,hpV⟩ := actual_capped_classical_supersolution_H10_pairing D.carrier.isOpen D.bounded
    p ε L hε hL v b hv hb Z hZnonneg hSignZ
  have hPairV : (fun x => ⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (gradient v x),
      wkpGradientCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x),
          wkpGradientCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ := by
    filter_upwards [hGrad] with x hx
    rw [hx]
  have hiV' := hiV.congr hPairV
  have hpV' := hpV.trans_eq (integral_congr_ae hPairV)
  obtain ⟨hiU,hpU⟩ := hweak Z
  have hUform : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z=
      fun x => ⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),
        wkpGradientCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ := by
    funext x
    simp only [nativeCappedFluxPair,cappedRegularizedFlux,one_mul,smul_smul]
  rw [hUform] at hiU hpU
  have hIdiff : Integrable (fun x =>
      ⟪Real.exp (b x) • (cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)-
        cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x)),
        wkpGradientCLM (nativeComparisonPositiveState U V) x⟫_ℝ)
      (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := by
    simpa only [smul_sub,inner_sub_left] using! hiU.sub hiV'
  have hTest : (∫ x,⟪Real.exp (b x) • (cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)-
        cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x)),
        wkpGradientCLM (nativeComparisonPositiveState U V) x⟫_ℝ
      ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ 0 := by
    simp only [smul_sub,inner_sub_left]
    change (∫ x,⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),
      wkpGradientCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ-
      ⟪Real.exp (b x) • cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x),
        wkpGradientCLM (Z : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ
      ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ 0
    rw [integral_sub hiU hiV',hpU,zero_sub]
    exact neg_nonpos.mpr hpV'
  have hUV := actual_capped_native_comparison_of_positive_test D.bounded p ε L hp hε hL b U V hZtrace hIdiff hTest
  filter_upwards [hUV,hVal] with x hu hv
  exact hu.trans_eq hv

end WeightedCalderon.CriticalRegularity
