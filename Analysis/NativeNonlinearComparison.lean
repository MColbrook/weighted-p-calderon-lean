module

public import CappedUniformStructure
public import PDE.Spaces.Sobolev.Calculus.Composition.PositivePart.Domain
public import PDE.Spaces.Sobolev.Inequalities.Poincare.FiniteExponent

/-!
# Actual native positive-part comparison for the canonical capped flux

A literal positive part of the actual H1 state difference is constructed;
its real weak gradient is localized to the positive set.  A nonpositive
actual flux difference tested against that positive part forces it to
vanish by true monotonicity and zero-boundary Poincare.  The admissible
positive-part trace and the supersolution inequality are explicit inputs
of this generic comparison step, to be constructed from actual boundary
order and classical barriers in later leaves.  No continuity of either
unknown gradient is used.
Author: Codex AI.  Reuse: PDEAtlas Team Apache-2.0
actual positive-part weak chain rule and zero-boundary Poincare, Mathlib
Lebesgue integral positivity and the proved actual capped monotonicity.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [Fact (0 < n)]
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
variable [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]

def nativeComparisonPositiveState (U V : WkpSpaceOn n 1 2 Ω) : WkpSpaceOn n 1 2 Ω :=
  lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part (U-V)

theorem nativeComparisonPositiveState_base_ae (U V : WkpSpaceOn n 1 2 Ω) :
    (wkpBaseCoordinateCLM (nativeComparisonPositiveState U V) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => max (wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM V x) 0 := by
  have hsub : (wkpBaseCoordinateCLM (U-V) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM V x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  exact (lipschitzCompositionOn_base_ae hΩ.isOpen Lp.lipschitzWith_pos_part (U-V)).trans
    (hsub.fun_comp (fun t : ℝ => max t 0))

theorem nativeComparisonPositiveState_gradient_ae (U V : WkpSpaceOn n 1 2 Ω) :
    (wkpGradientCLM (nativeComparisonPositiveState U V) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] fun x => if wkpBaseCoordinateCLM V x < wkpBaseCoordinateCLM U x then
        wkpGradientCLM U x-wkpGradientCLM V x else 0 := by
  have hbase : (wkpBaseCoordinateCLM (U-V) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM V x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hgrad : (wkpGradientCLM (U-V) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] fun x => wkpGradientCLM U x-wkpGradientCLM V x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hrow := ae_all_iff.mpr (fun i : Fin n => lipschitzCompositionOn_posPart_derivative_ae (U-V) i)
  filter_upwards [hbase,hgrad,wkpGradientCLM_apply_ae (U-V),
    wkpGradientCLM_apply_ae (nativeComparisonPositiveState U V),hrow] with x hb hg hs hz hr
  ext i
  rw [hz i]
  change wkpCoordinateCLM (singleDerivIndex n i) (nativeComparisonPositiveState U V) x = _
  have hri : wkpCoordinateCLM (singleDerivIndex n i) (nativeComparisonPositiveState U V) x =
      (if 0 < wkpBaseCoordinateCLM (U-V) x then
        wkpCoordinateCLM (singleDerivIndex n i) (U-V) x else 0) := hr i
  rw [hri,hb]
  simp only [sub_pos]
  split_ifs with hp
  · have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hg
    rw [hs i] at hi
    exact hi
  · rfl

theorem actual_capped_native_comparison_of_positive_test
    (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (U V : WkpSpaceOn n 1 2 Ω)
    (htrace : nativeComparisonPositiveState U V ∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hI : Integrable (fun x =>
      ⟪Real.exp (b x) • (cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)-
        cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x)),
        wkpGradientCLM (nativeComparisonPositiveState U V) x⟫_ℝ) (domainMeasure n Ω))
    (htest : (∫ x,⟪Real.exp (b x) • (cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)-
        cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x)),
        wkpGradientCLM (nativeComparisonPositiveState U V) x⟫_ℝ ∂domainMeasure n Ω) ≤ 0) :
    ∀ᵐ x ∂domainMeasure n Ω,wkpBaseCoordinateCLM U x ≤ wkpBaseCoordinateCLM V x := by
  let Z := nativeComparisonPositiveState U V
  let e := fun x => ⟪Real.exp (b x) • (cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x)-
    cappedRegularizedFlux p 1 ε L (wkpGradientCLM V x)),wkpGradientCLM Z x⟫_ℝ
  have hα : 0 < cappedLowerConstant p 1 ε L :=
    cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  have hbound : ∀ᵐ x ∂domainMeasure n Ω,
      Real.exp (b x)*cappedLowerConstant p 1 ε L*‖wkpGradientCLM Z x‖^2 ≤ e x := by
    filter_upwards [nativeComparisonPositiveState_gradient_ae U V] with x hx
    dsimp only [Z] at *
    dsimp only [e]
    rw [hx]
    split_ifs with hh
    · have hmono := cappedRegularizedFlux_strong_monotone p 1 ε L hp (by norm_num) hε hL
        (wkpGradientCLM U x) (wkpGradientCLM V x)
      simpa only [real_inner_smul_left,mul_assoc] using
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos (b x)).le
    · simp
  have hnonneg : 0 ≤ᵐ[domainMeasure n Ω] e := by
    filter_upwards [hbound] with x hx
    exact (mul_nonneg (mul_nonneg (Real.exp_pos _).le hα.le) (sq_nonneg _)).trans hx
  have he0 : (∫ x,e x ∂domainMeasure n Ω)=0 :=
    le_antisymm htest (integral_nonneg_of_ae hnonneg)
  have heAE : e =ᵐ[domainMeasure n Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hI).mp he0
  have hgzero : (wkpGradientCLM Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] 0 := by
    filter_upwards [hbound,heAE] with x hx hz
    have hpos : 0 < Real.exp (b x)*cappedLowerConstant p 1 ε L := mul_pos (Real.exp_pos _) hα
    have hh : ‖wkpGradientCLM Z x‖^2=0 := by
      have hnon : 0 ≤ ‖wkpGradientCLM Z x‖^2 := sq_nonneg _
      change e x=0 at hz
      rw [hz] at hx
      nlinarith only [hx,hnon,hpos]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have hg : wkpGradientCLM Z=0 := Lp.eq_zero_iff_ae_eq_zero.mpr hgzero
  have hZ : Z=0 := by
    obtain ⟨C,hC⟩ := exists_norm_le_wkpGradientCLM (Fact.out : 0 < n) hΩb (by norm_num : (1 : NNReal) ≤ 2)
    have hh := hC (⟨Z,htrace⟩ : Wkp0SpaceOn n 1 2 Ω)
    change ‖Z‖ ≤ (C : ℝ)*‖wkpGradientCLM Z‖ at hh
    rw [hg,norm_zero,mul_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hbzero : (wkpBaseCoordinateCLM Z : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] 0 := by
    rw [hZ,map_zero]
    exact Lp.coeFn_zero ℝ 2 (domainMeasure n Ω)
  filter_upwards [nativeComparisonPositiveState_base_ae U V,hbzero] with x hp hz
  have hh : max (wkpBaseCoordinateCLM U x-wkpBaseCoordinateCLM V x) 0=0 := hp.symm.trans hz
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hh)

end WeightedCalderon.CriticalRegularity
