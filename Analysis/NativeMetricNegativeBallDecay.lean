module

public import NativeMetricNegativeStripDecay
public import NativeNegativeRestriction
public import NativeMetricDivergenceTransport
public import NativeSuperlevelCutoffBudget

/-!
# Actual negative-strip lower-set decay on nested balls

Actual smooth ball cutoffs and native restrictions turn the genuine
negative-strip Sobolev estimate into an explicit lower-set recurrence.
Only the original field's upper norm, symmetry and positivity are global;
comparison lower ellipticity is used on the positive derivative strip.
The true forcing term survives, with no global lower-eigenvalue constant.
Matrix-load adaptation of the attributed scalar source: Codex AI; reuse the genuine ball cutoff,
restriction, matrix metric energy and true negative-strip proofs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem nativeMetricNegativeStripCutoffBudget_le_coarse {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {α Λ M μ D : ℝ} (hα : 0 ≤ α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hμ0 : -1 ≤ μ) (hμ1 : μ ≤ 1)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (hη : ‖testFunctionLpTop (Ω := V) η‖ ≤ 1)
    (hd : ∀ i, ‖partialTestFunctionLpTop (Ω := V) η i‖ ≤ D) :
    nativeMetricNegativeStripCutoffBudget (V := V) α Λ M μ η ≤
      (32*Λ*(n : ℝ)^2+8*α*n)*D^2+2*Λ*(n : ℝ)^2*M^2 := by
  have hsum : (∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖) ≤ (n : ℝ)*D :=
    (Finset.sum_le_sum (fun i _ => hd i)).trans_eq (by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul])
  have hs0 : 0 ≤ (∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hs2 := pow_le_pow_left₀ hs0 hsum 2
  have hdsq : (∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2) ≤ (n : ℝ)*D^2 :=
    (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hd i) 2)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul])
  have hηsq : ‖testFunctionLpTop (Ω := V) η‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hη 2
  have hHeight0 : 0 ≤ μ+1 := by linarith
  have hHeight2 : μ+1 ≤ 2 := by linarith
  have hHeightSq : (μ+1)^2 ≤ 4 := by nlinarith only [hHeight0,hHeight2]
  have hco : 8*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖)^2+
      2*α*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2 ≤
        (8*Λ*(n : ℝ)^2+2*α*n)*D^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 8*Λ),
      mul_le_mul_of_nonneg_left hdsq (by positivity : 0 ≤ 2*α)]
  have hc0 : 0 ≤ (8*Λ*(n : ℝ)^2+2*α*n)*D^2 := by positivity
  have hfirst := mul_le_mul hco hHeightSq (sq_nonneg _) hc0
  have hforce := mul_le_mul_of_nonneg_left hηsq
    (by positivity : 0 ≤ 2*Λ*(n : ℝ)^2*M^2)
  dsimp only [nativeMetricNegativeStripCutoffBudget]
  nlinarith only [hfirst,hforce]

theorem exists_uniform_metric_negative_ball_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A D : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j, ‖A i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      AESymmetricCoefficient A → AEPositiveSemidefiniteCoefficient A →
      ∀ (G : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω),
      (∀ w : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
          -nativeMatrixBilinear A G (fun i => derivCoordCLM i w)) →
      (∀ i,∀ᵐ x ∂domainMeasure n Ω, ‖G i x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω, -1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R θ ν μ : ℝ),
      0 < r → r < R → ball z R ⊆ Ω → θ < ν → ν < μ → -1 ≤ μ → μ ≤ 1 →
      (∀ i j, ∀ᵐ x ∂domainMeasure n Ω,
        0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x) →
      volume.real (ball z r ∩ {x | wkpBaseCoordinateCLM u x < ν}) ≤
        (C*(1+1/(R-r)^2)/(μ-ν)^2)^(q.toReal/2)*
          (volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < μ}))^(q.toReal/2) := by
  obtain ⟨Cs,hCs,hDecay⟩ := exists_uniform_metric_negative_strip_measure_decay hWb hq2 hqtop hq
  obtain ⟨D0,hD0,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := n)
  let B0 := 32*Λ*(n : ℝ)^2+8*α*n
  let H0 := B0*D0^2+2*Λ*(n : ℝ)^2*M^2+1
  let C := (Cs^2/α)*H0
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hH0 : 0 < H0 := by dsimp only [H0]; positivity
  have hfac : 0 < Cs^2/α := div_pos (sq_pos_of_pos hCs) hα
  refine ⟨C,mul_pos hfac hH0,?_⟩
  intro Ω hΩ hΩW A D hAnorm hDell hs hApos G u hu hf hlower z r R θ ν μ hr hrR hball hθν hνμ hμ0 hμ1 hmatch
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z (hr.trans hrR))
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hball u
  let a (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (A i j)
  let d (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (D i j)
  let g := fun i : Fin n => restrictDerivLp hball (G i)
  have ha (i j : Fin n) : ‖a i j‖ ≤ Λ := (norm_restrictDerivLp_le hball _).trans (hAnorm i j)
  have heq : ∀ w : H10SpaceOn n (ball z R),
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) v w =
        -nativeMatrixBilinear a g (fun i => derivCoordCLM i w) :=
    actual_matrix_divergence_equation_restrict hΩ.isOpen isOpen_ball hball A G u hu
  have hg : ∀ i,∀ᵐ x ∂domainMeasure n (ball z R), ‖g i x‖ ≤ M := by
    intro i
    filter_upwards [restrictDerivLp_apply_ae hball (G i),
      (hf i).filter_mono (ae_mono (Measure.restrict_mono hball le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hv := native_restricted_lower_bound isOpen_ball.measurableSet hball u (-1) hlower
  have hm := native_restricted_coefficient_match hball u θ A D hmatch
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut z r R hr hrR
  have hηnorm := native_cutoff_top_norm_le_one (V := ball z R) η hη01
  have hd := norm_partialTestFunctionLpTop_le_of_fderiv_bound (V := ball z R) η
    (div_nonneg hD0.le (sub_pos.mpr hrR).le) hηD
  have hbudget0 := nativeMetricNegativeStripCutoffBudget_le_coarse hα.le hΛ hM
    (div_nonneg hD0.le (sub_pos.mpr hrR).le) hμ0 hμ1 η hηnorm hd
  have hbudget : nativeMetricNegativeStripCutoffBudget (V := ball z R) α Λ M μ η ≤
      H0*(1+1/(R-r)^2) := by
    have hinv : 0 ≤ 1/(R-r)^2 := div_nonneg zero_le_one (sq_nonneg _)
    have hbD : 0 ≤ B0*D0^2 := mul_nonneg hB0 (sq_nonneg _)
    have hf0 : 0 ≤ 2*Λ*(n : ℝ)^2*M^2 := by positivity
    have hrew : B0*(D0/(R-r))^2+2*Λ*(n : ℝ)^2*M^2 = (B0*D0^2)*(1/(R-r)^2)+2*Λ*(n : ℝ)^2*M^2 := by rw [div_pow]; ring
    have hlarge : (B0*D0^2)*(1/(R-r)^2)+2*Λ*(n : ℝ)^2*M^2 ≤ H0*(1+1/(R-r)^2) := by
      dsimp only [H0]
      nlinarith only [hbD,hf0,hinv,mul_nonneg hf0 hinv]
    exact hbudget0.trans (hrew.trans_le hlarge)
  have hdcy := hDecay (ball z R) (hball.trans hΩW) v θ ν μ hθν hνμ hμ0 a d α (hDell.restrict hball)
    (native_restricted_matrix_symmetric hball A hs) (native_restricted_matrix_positive hball A hApos)
    Λ hΛ ha hm g heq M hM hg hv (ball z r) isOpen_ball.measurableSet η hη
    (fun x hx => hone x (ball_subset_closedBall hx))
  have hleft := native_restricted_base_predicate_real_measure isOpen_ball.measurableSet hball u (fun t => t < ν) (ball z r)
  have hleft' : (domainMeasure n (ball z R)).real (ball z r ∩ {x | wkpBaseCoordinateCLM v x < ν}) =
      volume.real (ball z r ∩ {x | wkpBaseCoordinateCLM u x < ν}) := by
    simpa only [inter_eq_right.mpr (ball_subset_ball hrR.le)] using hleft
  have hright := native_restricted_base_predicate_real_measure isOpen_ball.measurableSet hball u (fun t => t < μ) Set.univ
  have hright' : (domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM v x < μ} =
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < μ}) := by
    simpa only [Set.univ_inter,Set.inter_univ] using hright
  rw [hleft',hright'] at hdcy
  have hcoef : ((Cs^2*nativeMetricNegativeStripCutoffBudget (V := ball z R) α Λ M μ η/α)/(μ-ν)^2) ≤
      C*(1+1/(R-r)^2)/(μ-ν)^2 := by
    calc
      _ = ((Cs^2/α)*nativeMetricNegativeStripCutoffBudget (V := ball z R) α Λ M μ η)/(μ-ν)^2 := by ring
      _ ≤ ((Cs^2/α)*(H0*(1+1/(R-r)^2)))/(μ-ν)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hfac.le) (sq_nonneg _)
      _ = _ := by dsimp only [C]; ring
  have hraw0 : 0 ≤ (Cs^2*nativeMetricNegativeStripCutoffBudget (V := ball z R) α Λ M μ η/α)/(μ-ν)^2 :=
    div_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
      (nativeMetricNegativeStripCutoffBudget_nonneg hα.le hΛ hM hμ0 η)) hα.le) (sq_nonneg _)
  exact hdcy.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hraw0 hcoef (by positivity)) (Real.rpow_nonneg measureReal_nonneg _))


end WeightedCalderon.CriticalRegularity
