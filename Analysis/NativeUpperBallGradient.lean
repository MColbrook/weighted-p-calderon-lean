module

public import NativeUpperTruncation
public import NativeSuperlevelRestriction
public import NativeBoundedSuperlevelSobolev
public import NativeSuperlevelCutoffBudget
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry

/-!
# Actual positive-level gradient energy with the bounded scalar load retained

A true native weak equation on the double ball, with coefficients agreeing
with a uniform field only on the tested upper level, yields the actual
upper-superlevel gradient energy on the unit ball. The constructed cutoff,
true native truncation derivative and real tail/load estimates retain the
quantity (1-k)^2 + M*(1-k). This is the quantitative source of the finite
inhomogeneous strip-counting argument; no homogeneous equation or desired
gradient estimate is supplied.
Author: Codex AI; reuse pinned ball-cutoff/native
integral arguments and the genuine coefficient-changed Caccioppoli theorem.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_actual_upper_level_ball_gradient_energy {n : ℕ} [Fact (0 < n)]
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ G : ℝ, 0 < G ∧
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
      (∀ i j, ‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      ∀ (f : DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2))
        (u : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2)),
      IsInteriorWeakDivergenceSolution A f u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2), ‖f x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2), wkpBaseCoordinateCLM u x ≤ 1) →
      ∀ k : ℝ, 0 ≤ k → k < 1 →
      (∀ i j, ∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        k < wkpBaseCoordinateCLM u x → A i j x=D i j x) →
      (∑ i : Fin n,∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {x | k < wkpBaseCoordinateCLM u x},
        (wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤
        G*((1-k)^2+M*(1-k))*(domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2)).real univ := by
  let Euc := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : Euc) 2) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : Euc) (by norm_num : (0 : ℝ) < 2))
  obtain ⟨D0,hD0,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := n)
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut (0 : Euc) 1 2 zero_lt_one (by norm_num)
  let Z := (n : ℝ)*n*Λ*D0
  let G := (4*Z^2+2*α)/α^2
  have hG : 0 < G := by dsimp only [G]; positivity
  refine ⟨G,hG,?_⟩
  intro A D hDnorm hDell f u hu M hM hf hupper k hk hk1 hmatch
  let μ := domainMeasure n (ball (0 : Euc) 2)
  let T := nativeUpperTruncation u k
  let q : DerivLp n ∞ (ball (0 : Euc) 2) := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ (ball (0 : Euc) 2) := partialTestFunctionLpTop η i
  let E := ball (0 : Euc) 1 ∩ {x | k < wkpBaseCoordinateCLM u x}
  let e := μ.real {x | k < wkpBaseCoordinateCLM u x}
  have he : 0 ≤ e := measureReal_nonneg
  have hE : MeasurableSet E := isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hE2 : E ⊆ ball (0 : Euc) 2 := inter_subset_left.trans (ball_subset_ball (by norm_num))
  have hmeasure : μ.restrict E=volume.restrict E := by
    change (volume.restrict (ball (0 : Euc) 2)).restrict E=_
    rw [Measure.restrict_restrict hE,inter_eq_left.mpr hE2]
  have hcoord (i : Fin n) : (∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤
      ‖(q • wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 (ball (0 : Euc) 2))‖^2 := by
    let X : DerivLp n 2 (ball (0 : Euc) 2) := q • wkpCoordinateCLM (singleDerivIndex n i) T
    have hrep : ∀ᵐ x ∂μ, x ∈ E → X x=wkpCoordinateCLM (singleDerivIndex n i) u x := by
      filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) q (wkpCoordinateCLM (singleDerivIndex n i) T),
        testFunctionLpTop_apply_ae (Ω := ball (0 : Euc) 2) η,nativeUpperTruncation_derivative_ae u k i]
        with x hx hqx htx hxe
      change X x=q x*wkpCoordinateCLM (singleDerivIndex n i) T x at hx
      have hpos : k < wkpBaseCoordinateCLM u x := hxe.2
      rw [hx,hqx,htx,if_pos hpos,hone x (ball_subset_closedBall hxe.1),one_mul]
    calc
      _ = ∫ x in E,(X x)^2 ∂μ := by
        rw [← hmeasure]
        apply integral_congr_ae
        filter_upwards [hrep.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem hE]
          with x hx hxe
        exact congrArg (fun t : ℝ => t^2) (hx hxe).symm
      _ ≤ ∫ x,(X x)^2 ∂μ := setIntegral_le_integral (Lp.memLp X).integrable_sq (.of_forall fun _ => sq_nonneg _)
      _ = _ := (Lp.norm_sq_eq_integral_sq X).symm
  have hηnorm := native_cutoff_top_norm_le_one (V := ball (0 : Euc) 2) η hη01
  have hd := norm_partialTestFunctionLpTop_le_of_fderiv_bound (V := ball (0 : Euc) 2) η
    (by norm_num; positivity : 0 ≤ D0/(2-1)) hηD
  norm_num only [show (2 : ℝ)-1=1 by norm_num,div_one] at hd
  have hsum : (∑ i : Fin n,∑ j : Fin n,‖D i j‖*‖d i‖) ≤ Z :=
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul (hDnorm i j) (hd i) (norm_nonneg _) hΛ))).trans_eq (by
        simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
        dsimp only [Z]
        ring)
  have hsumSq := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)))) hsum 2
  have hTail := native_superlevel_tail_norm_of_upper_bound u 1 k hk1.le hupper
  have hmShift : ∀ i j, ∀ᵐ x ∂μ, 0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=D i j x := by
    intro i j
    filter_upwards [native_shifted_base_ae u k,hmatch i j] with x hx hxy hpos
    rw [hx] at hpos
    exact hxy (sub_pos.mp hpos)
  have hEnergy := native_superlevel_gradient_sq_le_measure_of_coefficient_change A D hDell f u hu hM hf k hmShift η hη
  dsimp only at hEnergy
  rw [native_shifted_superlevel_measure_identity u k] at hEnergy
  have hηsq : ‖q‖^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hηnorm 2
  have hfirst : 4*(∑ i : Fin n,∑ j : Fin n,‖D i j‖*‖d i‖)^2*‖wkpBaseCoordinateCLM T‖^2 ≤
      4*Z^2*((1-k)^2*e) := mul_le_mul (by nlinarith only [hsumSq]) hTail.2 (sq_nonneg _) (by positivity)
  have hhalf : e^(1/2 : ℝ)*e^(1/2 : ℝ)=e := by rw [← sq,← Real.sqrt_eq_rpow,Real.sq_sqrt he]
  have hforce : 2*α*‖q‖^2*M*e^(1/2 : ℝ)*‖wkpBaseCoordinateCLM T‖ ≤ 2*α*M*(1-k)*e := by
    calc
      _ ≤ 2*α*1*M*e^(1/2 : ℝ)*((1-k)*e^(1/2 : ℝ)) := by gcongr <;> first | exact hηsq | exact hTail.1
      _ = 2*α*M*(1-k)*(e^(1/2 : ℝ)*e^(1/2 : ℝ)) := by ring
      _ = _ := by rw [hhalf]
  have hgrad : α^2*(∑ i : Fin n,∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤
      α^2*(∑ i : Fin n,‖q • wkpCoordinateCLM (singleDerivIndex n i) T‖^2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hcoord i)) (sq_nonneg α)
  have hraw : α^2*(∑ i : Fin n,∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤
      (4*Z^2*(1-k)^2+2*α*M*(1-k))*e :=
    hgrad.trans (hEnergy.trans ((add_le_add hfirst hforce).trans_eq (by ring)))
  have hco : 4*Z^2*(1-k)^2+2*α*M*(1-k) ≤ (4*Z^2+2*α)*((1-k)^2+M*(1-k)) := by
    nlinarith only [mul_nonneg (sq_nonneg Z) (mul_nonneg hM (sub_nonneg.mpr hk1.le)),
      mul_nonneg hα.le (sq_nonneg (1-k))]
  have heTotal : e ≤ μ.real univ := measureReal_mono (subset_univ _)
  have htotal := mul_le_mul hco heTotal he (by positivity)
  have hbound := hraw.trans htotal
  calc
    _ ≤ ((4*Z^2+2*α)*((1-k)^2+M*(1-k))*μ.real univ)/α^2 :=
      (le_div_iff₀ (sq_pos_of_pos hα)).mpr (by nlinarith only [hbound])
    _ = _ := by dsimp only [G,μ]; ring


end WeightedCalderon.CriticalRegularity
