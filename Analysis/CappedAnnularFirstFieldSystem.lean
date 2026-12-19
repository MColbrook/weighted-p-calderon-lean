module

public import CappedActualComponentSystem
public import CappedCollarCoefficient

/-!
# Actual uniformly elliptic derivative equations on genuine capped annuli

The actual capped weighted weak PDE and energy construct every local H2
state, actual vector infinity class, literal derivative matrix and loads.
A genuine absolute gradient annulus supplies a positive component-relative
collar, using the true max-component/vector norm comparison and a fixed
upper cap B. The constructed clipped coefficient therefore equals the
actual derivative matrix on the whole ball. Uniform lower/upper/load
constants precede epsilon,L and the weak state. No H2, coefficient,
normalized-equation, derivative or estimate certificate is supplied.
The original noncritical capped-tail construction supplies the displayed
actual annulus in the subsequent original-solution specialization.
Author: Codex AI; reused actual source and native
coefficient-collar attributions remain in their imported modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_actual_capped_annular_first_field_system {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (hBall : closedBall z r ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 c B : ℝ) (hE0 : 0 ≤ E0) (hc : 0 < c) (hB : 0 < B) :
    ∃ α Λ M : ℝ,0 < α ∧ 0 ≤ Λ ∧ 0 ≤ M ∧
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ T : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      (∀ᵐ x ∂volume.restrict (ball z r),c ≤ ‖wkpGradientCLM U x‖ ∧ ‖wkpGradientCLM U x‖ ≤ B) →
      ∃ (W : WkpSpaceOn n 2 2 (ball z r))
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n (ball z r)))
        (A : Fin n → Fin n → DerivLp n ∞ (ball z r)) (F : Fin n → DerivLp n 2 (ball z r)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=restrictCLM isOpen_ball.measurableSet (ball_subset_closedBall.trans hBall) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B ∧ AEUniformlyElliptic A α ∧ (∀ i j,‖A i j‖ ≤ Λ) ∧
        (∀ k,∀ᵐ x ∂domainMeasure n (ball z r),‖F k x‖ ≤ M) ∧
        ∀ k,IsInteriorWeakDivergenceSolution A (F k) (partialDerivCLM k W) := by
  let κ := min (c/(B+1)) (1/2)
  let θ := κ/2
  have hκ : 0 < κ := lt_min (div_pos hc (by positivity)) (by norm_num)
  have hκ1 : κ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hθ : 0 < θ := half_pos hκ
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hθκ : θ ≤ κ := by dsimp only [θ]; linarith
  have hκB : κ*B ≤ c := by
    have hκc := (le_div_iff₀ (by positivity : 0 < B+1)).mp (min_le_left (c/(B+1)) (1/2 : ℝ))
    change κ*(B+1) ≤ c at hκc
    nlinarith only [hκc,hκ.le]
  obtain ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,_,hSystem⟩ :=
    exists_actual_maximum_component_normalized_capped_gradient_system hΩ hΩb hΩne
      (closedBall z r) (isCompact_closedBall _ _) hBall p θ hp hθ hθ1 b hb hbc E0 hE0
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z r) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hr)
  refine ⟨α,Λ,M*B,hα,hΛ,mul_nonneg hM hB.le,?_⟩
  intro ε L hε hε1 hL U hweak henergy hAnnulus
  have hClosure : closure (ball z r) ⊆ closedBall z r := isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall
  obtain ⟨W,Q,hW,hQ,hQB0,hQcap,hcase⟩ := hSystem (ball z r) hClosure ε L hε hε1 hL U hweak henergy
  have hGradRep : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n (ball z r)] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae isOpen_ball.measurableSet (ball_subset_closedBall.trans hBall) U
  have hAnnulusW : ∀ᵐ x ∂domainMeasure n (ball z r),
      c ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ∧
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ B := by
    filter_upwards [hGradRep,hAnnulus] with x hx hax
    simpa only [hx] using hax
  have hQB : ‖Q‖ ≤ B := by
    apply Lp.norm_top_le_of_ae_bound hB.le
    filter_upwards [hQ,hAnnulusW] with x hx hax
    rw [hx]
    exact hax.2
  have hμ : 0 < ‖Q‖ := by
    by_contra h
    have hZero : ‖Q‖=0 := le_antisymm (le_of_not_gt h) (norm_nonneg Q)
    have hGZero : ∀ᵐ x ∂domainMeasure n (ball z r),
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ 0 := by
      simpa only [hZero] using hQcap
    have hν : domainMeasure n (ball z r) ≠ 0 := by
      intro hz
      have hh := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ Set.univ) hz
      simp only [domainMeasure,Measure.restrict_apply_univ] at hh
      exact (measure_ball_pos volume z hr).ne' hh
    letI : NeZero (domainMeasure n (ball z r)) := ⟨hν⟩
    obtain ⟨x,hx⟩ := (hAnnulusW.and hGZero).exists
    linarith [hx.1.1,hx.2]
  rcases hcase with hz | ⟨_,A,D,F,hArep,hDrep,hDnorm,hDell,hFrep,hFbound,hEquations,hSigned⟩
  · exact False.elim ((ne_of_gt hμ) hz.1)
  have hCollar : ∀ᵐ x ∂volume.restrict (ball z r),
      κ*nativeMaximumComponentAmplitude (domainMeasure n (ball z r)) Q ≤
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ := by
    filter_upwards [hAnnulusW] with x hx
    exact (mul_le_mul_of_nonneg_left
      ((native_maximum_component_amplitude_le_vector (domainMeasure n (ball z r)) Q).trans hQB) hκ.le).trans
        (hκB.trans hx.1)
  obtain ⟨hAnorm,hAell⟩ := capped_relative_coefficients_uniform_elliptic_on_component_collar
    (Subset.refl (ball z r)) W Q p ε L θ α0 κ hθ.le hθκ (fun x => Real.exp (b x))
      hQcap hCollar A D hArep hDrep hDnorm hDell
  have hAell' : AEUniformlyElliptic A α := by
    simpa only [restrictDerivLp_self,ContinuousLinearMap.id_apply] using hAell
  have hAnorm' (i j : Fin n) : ‖A i j‖ ≤ Λ := by
    simpa only [restrictDerivLp_self,ContinuousLinearMap.id_apply] using hAnorm i j
  refine ⟨W,Q,A,F,hW,hQ,hQB,hAell',hAnorm',?_,hEquations⟩
  intro k
  exact (hFbound k).mono (fun _ hx => hx.trans (mul_le_mul_of_nonneg_left hQB hM))


end WeightedCalderon.CriticalRegularity
