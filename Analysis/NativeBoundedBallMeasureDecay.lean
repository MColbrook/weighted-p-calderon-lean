module

public import NativeSuperlevelRestriction
public import NativeSuperlevelCutoffBudget

/-!
# Actual bounded native states yield nested-ball measure decay

The ball atlas, smooth cutoff and true graph/field/load restrictions are
constructed. The derived inequality uses the literal ambient higher- and
lower-superlevel measures, with an explicit inverse squared radius gap
and level gap. The outside constant is uniform before every domain,
coefficient tuple and state inside a fixed bounded set. Positive-level
coefficient matching is used only at the actual tested lower level.
Author: Codex AI; reuse PDEAtlas's quantitative ball
cutoffs, operational ball atlas and actual native restriction maps.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_uniform_bounded_ball_superlevel_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A B : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j, ‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α →
      ∀ (f : DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω), IsInteriorWeakDivergenceSolution A f u →
      (∀ᵐ x ∂domainMeasure n Ω, ‖f x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω, wkpBaseCoordinateCLM u x ≤ 1) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R k h : ℝ),
      0 < r → r < R → ball z R ⊆ Ω → 0 ≤ k → k < h → k ≤ 1 →
      (∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x) →
      volume.real (ball z r ∩ {x | h < wkpBaseCoordinateCLM u x}) ≤
        (C*(1+1/(R-r)^2)/(h-k)^2)^(q.toReal/2)*
          (volume.real (ball z R ∩ {x | k < wkpBaseCoordinateCLM u x}))^(q.toReal/2) := by
  obtain ⟨Cs,hCs,hDecay⟩ := exists_uniform_bounded_superlevel_measure_decay hWb hq2 hqtop hq hα hΛ
  obtain ⟨D,hD,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := n)
  let B0 := 8*((n : ℝ)*n*Λ)^2+2*α^2*n
  let H0 := B0*D^2+4*α*M+1
  let C := (Cs^2/α^2)*H0
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hH0 : 0 < H0 := by dsimp only [H0]; positivity
  have hfac : 0 < Cs^2/α^2 := div_pos (sq_pos_of_pos hCs) (sq_pos_of_pos hα)
  refine ⟨C,mul_pos hfac hH0,?_⟩
  intro Ω hΩ hΩW A B hBnorm hBell f u hu hf hupper z r R k h hr hrR hball hk0 hkh hk1 hmatch
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z (hr.trans hrR))
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hball u
  let a (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (A i j)
  let b (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (B i j)
  let g : DerivLp n 2 (ball z R) := restrictDerivLp hball f
  have hb (i j : Fin n) : ‖b i j‖ ≤ Λ := (norm_restrictDerivLp_le hball _).trans (hBnorm i j)
  have heq : IsInteriorWeakDivergenceSolution a g v := hu.restrict isOpen_ball hball
  have hg : ∀ᵐ x ∂domainMeasure n (ball z R), ‖g x‖ ≤ M := by
    filter_upwards [restrictDerivLp_apply_ae hball f,
      hf.filter_mono (ae_mono (Measure.restrict_mono hball le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hv := native_restricted_upper_bound isOpen_ball.measurableSet hball u 1 hupper
  have hm := native_restricted_coefficient_match hball u k A B hmatch
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut z r R hr hrR
  have hηnorm := native_cutoff_top_norm_le_one (V := ball z R) η hη01
  have hd := norm_partialTestFunctionLpTop_le_of_fderiv_bound (V := ball z R) η
    (div_nonneg hD.le (sub_pos.mpr hrR).le) hηD
  have hbudget0 := nativeSuperlevelCutoffBudget_le_coarse hα.le hΛ hM
    (div_nonneg hD.le (sub_pos.mpr hrR).le) hk1 (by linarith : 1-k ≤ 1) η hηnorm hd
  have hbudget : nativeSuperlevelCutoffBudget (V := ball z R) α Λ M 1 k η ≤
      H0*(1+1/(R-r)^2) := by
    have hinv : 0 ≤ 1/(R-r)^2 := div_nonneg zero_le_one (sq_nonneg _)
    have hbD : 0 ≤ B0*D^2 := mul_nonneg hB0 (sq_nonneg _)
    have hf0 : 0 ≤ 4*α*M := by positivity
    have hrew : B0*(D/(R-r))^2+4*α*M = (B0*D^2)*(1/(R-r)^2)+4*α*M := by rw [div_pow]; ring
    have hlarge : (B0*D^2)*(1/(R-r)^2)+4*α*M ≤ H0*(1+1/(R-r)^2) := by
      dsimp only [H0]
      nlinarith only [hbD,hf0,hinv,mul_nonneg hf0 hinv]
    exact hbudget0.trans (hrew.trans_le hlarge)
  have hdcy := hDecay (ball z R) (hball.trans hΩW) a b hb (hBell.restrict hball) g v heq M hM hg
    1 k h hkh hk1 hv hm (ball z r) isOpen_ball.measurableSet η hη
    (fun x hx => hone x (ball_subset_closedBall hx))
  have hleft := native_restricted_superlevel_real_measure isOpen_ball.measurableSet hball u h (ball z r)
  have hleft' : (domainMeasure n (ball z R)).real (ball z r ∩ {x | h < wkpBaseCoordinateCLM v x}) =
      volume.real (ball z r ∩ {x | h < wkpBaseCoordinateCLM u x}) := by
    simpa only [inter_eq_right.mpr (ball_subset_ball hrR.le)] using hleft
  have hright := native_restricted_superlevel_real_measure isOpen_ball.measurableSet hball u k Set.univ
  have hright' : (domainMeasure n (ball z R)).real {x | k < wkpBaseCoordinateCLM v x} =
      volume.real (ball z R ∩ {x | k < wkpBaseCoordinateCLM u x}) := by
    simpa only [Set.univ_inter,Set.inter_univ] using hright
  rw [hleft',hright'] at hdcy
  have hcoef : ((Cs^2*nativeSuperlevelCutoffBudget (V := ball z R) α Λ M 1 k η/α^2)/(h-k)^2) ≤
      C*(1+1/(R-r)^2)/(h-k)^2 := by
    calc
      _ = ((Cs^2/α^2)*nativeSuperlevelCutoffBudget (V := ball z R) α Λ M 1 k η)/(h-k)^2 := by ring
      _ ≤ ((Cs^2/α^2)*(H0*(1+1/(R-r)^2)))/(h-k)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hfac.le) (sq_nonneg _)
      _ = _ := by dsimp only [C]; ring
  have hraw0 : 0 ≤ (Cs^2*nativeSuperlevelCutoffBudget (V := ball z R) α Λ M 1 k η/α^2)/(h-k)^2 :=
    div_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
      (nativeSuperlevelCutoffBudget_nonneg hα.le hM hk1 η)) (sq_nonneg _)) (sq_nonneg _)
  refine hdcy.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hraw0 hcoef (by positivity)) (Real.rpow_nonneg measureReal_nonneg _))


end WeightedCalderon.CriticalRegularity
