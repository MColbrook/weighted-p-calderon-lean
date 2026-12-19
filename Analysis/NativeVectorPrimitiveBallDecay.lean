module

public import NativeVectorPrimitiveMeasureDecay
public import NativeVectorPrimitiveBallCutoff
public import NativePrimitiveRestriction
public import InteriorVectorEquationTransport

/-!
# Actual nested-ball lower-set decay from bounded flux primitives

Genuine native restrictions preserve the actual weak PDE, lower
ellipticity and proved primitive row identities. Constructed smooth
second-order cutoffs supply the true inverse fourth-power gap budget.
The literal actual lower-set measures satisfy the resulting q/2 decay,
with one constant before all balls, fields and states. No derivative
matrix upper bound or desired recurrence is supplied.
Author: Codex AI; true restriction, cutoff and
Sobolev attributions are retained in the imported modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_uniform_vector_primitive_negative_ball_measure_decay {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α C M B : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ Cd : ℝ,0 < Cd ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω],
      Ω ⊆ W → ∀ A : Fin n → Fin n → DerivLp n ∞ Ω,AEUniformlyElliptic A α →
      ∀ (F : Fin n → DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω),
      (∀ v : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n Ω,‖F j x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n Ω,-1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (H : Fin n → WkpSpaceOn n 1 2 Ω) (β : DerivLp n ∞ Ω) (k : Fin n),‖β‖ ≤ B →
      (∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) →
      (∀ i,∀ᵐ x ∂domainMeasure n Ω,‖wkpBaseCoordinateCLM (H i) x‖ ≤ C) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r R ν μ : ℝ),
      0 < r → r < R → ball z R ⊆ Ω → ν < μ → -1 ≤ μ → μ ≤ 1 →
      volume.real (ball z r ∩ {x | wkpBaseCoordinateCLM u x < ν}) ≤
        (Cd*(1+1/(R-r)^4)/(μ-ν)^2)^(q.toReal/2)*
          (volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < μ}))^(q.toReal/2) := by
  obtain ⟨S,hS,hDecay⟩ := exists_uniform_vector_primitive_lower_measure_decay hWb hq2 hqtop hq
  obtain ⟨H0,hH0,hCutoff⟩ := exists_ball_cutoffs_with_uniform_vector_primitive_budget hα.le hC hM hB
  let Cd := (S^2/α^2)*H0
  have hfac : 0 < S^2/α^2 := div_pos (sq_pos_of_pos hS) (sq_pos_of_pos hα)
  refine ⟨Cd,mul_pos hfac hH0,?_⟩
  intro Ω hΩ hΩW A hA F u hu hf hlower H β k hβ hRow hH z r R ν μ hr hrR hball hνμ hμ0 hμ1
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z (hr.trans hrR))
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hball u
  let a (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hball (A i j)
  let g := fun j : Fin n => restrictDerivLp hball (F j)
  let J (i : Fin n) : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hball (H i)
  let βv : DerivLp n ∞ (ball z R) := restrictDerivLp hball β
  have heq : ∀ w : H10SpaceOn n (ball z R),
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) v w =
        -(∑ j,⟪g j,derivCoordCLM j w⟫_ℝ) :=
    actual_vector_divergence_equation_restrict hΩ.isOpen isOpen_ball hball A F u hu
  have hg : ∀ j,∀ᵐ x ∂domainMeasure n (ball z R),‖g j x‖ ≤ M := by
    intro j
    filter_upwards [restrictDerivLp_apply_ae hball (F j),
      (hf j).filter_mono (ae_mono (Measure.restrict_mono hball le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hv := native_restricted_lower_bound isOpen_ball.measurableSet hball u (-1) hlower
  have hJ (i : Fin n) := native_restricted_H1_base_bound isOpen_ball.measurableSet hball (H i) C (hH i)
  have hβv : ‖βv‖ ≤ B := (norm_restrictDerivLp_le hball β).trans hβ
  have hRows := native_restricted_primitive_row isOpen_ball.measurableSet hball A u H β k hRow
  obtain ⟨η,hη,hone,hη01,hbudget⟩ := hCutoff z r R hr hrR
  have hbudget' := hbudget (ball z R) ‖βv‖ μ (norm_nonneg βv) hβv hμ0 hμ1 k
  have hdcy := hDecay (ball z R) (hball.trans hΩW) a α (hA.restrict hball) g v heq ν μ hνμ hμ0 hv
    J βv k hRows C M hC hM hJ hg (ball z r) isOpen_ball.measurableSet η hη
    (fun x hx => hone x (ball_subset_closedBall hx))
  have hleft := native_restricted_base_predicate_real_measure isOpen_ball.measurableSet hball u (fun t => t < ν) (ball z r)
  have hleft' : (domainMeasure n (ball z R)).real (ball z r ∩ {x | wkpBaseCoordinateCLM v x < ν})=
      volume.real (ball z r ∩ {x | wkpBaseCoordinateCLM u x < ν}) := by
    simpa only [inter_eq_right.mpr (ball_subset_ball hrR.le)] using hleft
  have hright := native_restricted_base_predicate_real_measure isOpen_ball.measurableSet hball u (fun t => t < μ) Set.univ
  have hright' : (domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM v x < μ}=
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < μ}) := by
    simpa only [Set.univ_inter,Set.inter_univ] using hright
  rw [hleft',hright'] at hdcy
  have hcoef : ((S^2*nativeVectorPrimitiveCutoffBudget (V := ball z R) α C M ‖βv‖ μ k η/α^2)/(μ-ν)^2) ≤
      Cd*(1+1/(R-r)^4)/(μ-ν)^2 := by
    calc
      _ = ((S^2/α^2)*nativeVectorPrimitiveCutoffBudget (V := ball z R) α C M ‖βv‖ μ k η)/(μ-ν)^2 := by ring
      _ ≤ ((S^2/α^2)*(H0*(1+1/(R-r)^4)))/(μ-ν)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget' hfac.le) (sq_nonneg _)
      _ = _ := by dsimp only [Cd]; ring
  have hraw0 : 0 ≤ (S^2*nativeVectorPrimitiveCutoffBudget (V := ball z R) α C M ‖βv‖ μ k η/α^2)/(μ-ν)^2 :=
    div_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
      (nativeVectorPrimitiveCutoffBudget_nonneg hα.le hC hM (norm_nonneg βv) hμ0 k η)) (sq_nonneg α)) (sq_nonneg _)
  exact hdcy.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hraw0 hcoef (by positivity)) (Real.rpow_nonneg measureReal_nonneg _))


end WeightedCalderon.CriticalRegularity
