module

public import NativeSuperlevelRestriction
public import InteriorVectorSobolevMeasure

/-! Actual nested-ball superlevel measure decay for genuine bounded VECTOR
divergence loads. True restriction, compact test/cutoff, native Sobolev gain
and vector Caccioppoli derive the complete q/2 superlinear recurrence.
Constants precede ALL subdomains/states/coefficients in a fixed bounded set.
Codex AI; attributed adaptation of NativeBoundedBallMeasureDecay and its
pinned PDEAtlas/Mathlib geometry, restriction and measure proofs. -/
@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_uniform_actual_vector_ball_superlevel_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A B : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j, ‖B i j‖ ≤ Λ) → AEUniformlyElliptic B α → AESymmetricCoefficient B →
      ∀ (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω),
      (∀ v : H10SpaceOn n Ω,interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n Ω, ‖F j x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω, wkpBaseCoordinateCLM u x ≤ 1) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R k h : ℝ),
      0 < r → r < R → ball z R ⊆ Ω → 0 ≤ k → k < h → k ≤ 1 →
      (∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=B i j x) →
      volume.real (ball z r ∩ {x | h < wkpBaseCoordinateCLM u x}) ≤
        (C*(1+1/(R-r)^2)/(h-k)^2)^(q.toReal/2)*
          (volume.real (ball z R ∩ {x | k < wkpBaseCoordinateCLM u x}))^(q.toReal/2) := by
  obtain ⟨Cs,hCs,hDecay⟩ := exists_uniform_actual_vector_superlevel_measure_decay hWb hq2 hqtop hq hα hΛ
  obtain ⟨D,hD,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := n)
  let B0 := (16*α*(n:ℝ)^2*Λ+6*α^2)*n
  let H0 := B0*D^2+24*n*M^2+1
  let C := (Cs^2/α^2)*H0
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hH0 : 0 < H0 := by dsimp only [H0]; positivity
  have hfac : 0 < Cs^2/α^2 := div_pos (sq_pos_of_pos hCs) (sq_pos_of_pos hα)
  refine ⟨C,mul_pos hfac hH0,?_⟩
  intro Ω hΩ hΩW A B hBnorm hBell hSym F u hu hf hupper z r R k h hr hrR hball hk0 hkh hk1 hmatch
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z (hr.trans hrR))
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hball u
  let a (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (A i j)
  let b (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (B i j)
  let g (j : Fin n) : DerivLp n 2 (ball z R) := restrictDerivLp hball (F j)
  have hb (i j : Fin n) : ‖b i j‖ ≤ Λ := (norm_restrictDerivLp_le hball _).trans (hBnorm i j)
  have heq := actual_vector_divergence_equation_restrict hΩ.isOpen isOpen_ball hball A F u hu
  have hSymb : AESymmetricCoefficient b := by
    intro i j
    filter_upwards [restrictDerivLp_apply_ae hball (B i j),
      restrictDerivLp_apply_ae hball (B j i),
      (hSym i j).filter_mono (ae_mono (domainMeasure_le hball))] with x hx hy hz
    change b i j x=b j i x
    rw [hx,hy,hz]
  have hg (j : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z R),‖g j x‖ ≤ M := by
    filter_upwards [restrictDerivLp_apply_ae hball (F j),
      (hf j).filter_mono (ae_mono (domainMeasure_le hball))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hv := native_restricted_upper_bound isOpen_ball.measurableSet hball u 1 hupper
  have hm := native_restricted_coefficient_match hball u k A B hmatch
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut z r R hr hrR
  have hBudget :
      interiorVectorSuperlevelBudget n α Λ M 1 k (D/(R-r)) ≤ H0*(1+1/(R-r)^2) := by
    have hHeight : (1-k)^2 ≤ 1 := by nlinarith only [hk0,hk1]
    have hInv : 0 ≤ 1/(R-r)^2 := by positivity
    have hB : 0 ≤ B0*D^2 := mul_nonneg hB0 (sq_nonneg _)
    have hForce : 0 ≤ 24*(n:ℝ)*M^2 := by positivity
    have hFirst := mul_le_mul_of_nonneg_left hHeight
      (show 0 ≤ B0*(D/(R-r))^2 by positivity)
    have hRewrite : B0*(D/(R-r))^2=(B0*D^2)*(1/(R-r)^2) := by rw [div_pow];ring
    dsimp only [interiorVectorSuperlevelBudget] at *
    change B0*(D/(R-r))^2*(1-k)^2+24*n*M^2 ≤ H0*(1+1/(R-r)^2)
    rw [hRewrite] at hFirst ⊢
    dsimp only [H0]
    nlinarith only [hFirst,hB,hForce,hInv,mul_nonneg hForce hInv]
  have hdcy := hDecay (ball z R) (hball.trans hΩW) a b hb (hBell.restrict hball)
    hSymb g v heq M hM hg 1 k h hkh hk1 hv hm
    (ball z r) isOpen_ball.measurableSet η hη
    (fun x hx => hone x (ball_subset_closedBall hx)) hη01
    (D/(R-r)) (div_nonneg hD.le (sub_pos.mpr hrR).le) hηD
  have hleft := native_restricted_superlevel_real_measure isOpen_ball.measurableSet hball u h (ball z r)
  have hleft' : (domainMeasure n (ball z R)).real (ball z r ∩ {x | h < wkpBaseCoordinateCLM v x}) =
      volume.real (ball z r ∩ {x | h < wkpBaseCoordinateCLM u x}) := by
    simpa only [inter_eq_right.mpr (ball_subset_ball hrR.le)] using hleft
  have hright := native_restricted_superlevel_real_measure isOpen_ball.measurableSet hball u k Set.univ
  have hright' : (domainMeasure n (ball z R)).real {x | k < wkpBaseCoordinateCLM v x} =
      volume.real (ball z R ∩ {x | k < wkpBaseCoordinateCLM u x}) := by
    simpa only [Set.univ_inter,Set.inter_univ] using hright
  rw [hleft',hright'] at hdcy
  have hcoef : ((Cs^2*interiorVectorSuperlevelBudget n α Λ M 1 k (D/(R-r))/α^2)/(h-k)^2) ≤
      C*(1+1/(R-r)^2)/(h-k)^2 := by
    calc
      _ = ((Cs^2/α^2)*interiorVectorSuperlevelBudget n α Λ M 1 k (D/(R-r)))/(h-k)^2 := by ring
      _ ≤ ((Cs^2/α^2)*(H0*(1+1/(R-r)^2)))/(h-k)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget hfac.le) (sq_nonneg _)
      _ = _ := by dsimp only [C]; ring
  have hraw0 : 0 ≤ (Cs^2*interiorVectorSuperlevelBudget n α Λ M 1 k (D/(R-r))/α^2)/(h-k)^2 :=
    div_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
      (show 0 ≤ interiorVectorSuperlevelBudget n α Λ M 1 k (D/(R-r)) by
        dsimp only [interiorVectorSuperlevelBudget];positivity)) (sq_nonneg _)) (sq_nonneg _)
  refine hdcy.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hraw0 hcoef (by positivity)) (Real.rpow_nonneg measureReal_nonneg _))


end WeightedCalderon.CriticalRegularity
