module

public import InteriorVectorUpperAlternative
public import InteriorVectorBallPullback
public import NativePredicatePullback

/-! Radius-uniform true interior VECTOR divergence upper alternative. Actual
H1/coefficients, compact tests, every load component and literal lower-set
volume are transported by a genuine affine ball map. The load factor is R,
not the scalar-forcing R^2. One small radius and strict drop precede all
centres/states/caps. Codex AI; attributed NativeScaleUpperAlternative and
pinned PDEAtlas/Mathlib actual pullback, measure and De Giorgi proofs. -/
@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal Sobolev InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_scale_uniform_actual_vector_upper_alternative
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M m k0 : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hm : 0 < m)
    (hk0 : 0 ≤ k0) (hk01 : k0 < 1) :
    ∃ R0 τ : ℝ, 0 < R0 ∧ R0 ≤ 1 ∧ k0 < τ ∧ τ < 1 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 →
      ∀ [hPhys : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z (R*2))],
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball z (R*2)),
      (∀ i j,‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α → AESymmetricCoefficient D →
      ∀ (F : Fin n → DerivLp n 2 (ball z (R*2))) (u : WkpSpaceOn n 1 2 (ball z (R*2))),
      (∀ v : H10SpaceOn n (ball z (R*2)),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n (ball z (R*2)),‖F j x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n (ball z (R*2)),wkpBaseCoordinateCLM u x ≤ 1) →
      m*R^n ≤ (volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM u x ≤ k0} →
      (∀ i j,∀ᵐ x ∂domainMeasure n (ball z (R*2)),
        k0 < wkpBaseCoordinateCLM u x → A i j x=D i j x) →
      ∀ᵐ x ∂volume.restrict (ball z (R/2)),wkpBaseCoordinateCLM u x ≤ τ := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : E) 2) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : E) (by norm_num))
  obtain ⟨δ,τ,hδ,hδ1,hkτ,hτ1,hAlternative⟩ :=
    exists_actual_vector_upper_alternative hq2 hq hα hΛ hm hk0 hk01
  let R0 := min 1 (δ/(M+1))
  have hR0 : 0 < R0 := lt_min zero_lt_one (div_pos hδ (by linarith))
  refine ⟨R0,τ,hR0,min_le_left _ _,hkτ,hτ1,?_⟩
  intro z R hR hRR0 hPhys A D hDnorm hDell hSym F u hu hf hupper hlower hmatch
  have hR1 : R ≤ 1 := hRR0.trans (min_le_left _ _)
  have hRδ : R ≤ δ/(M+1) := hRR0.trans (min_le_right _ _)
  have hRM : R*(M+1) ≤ δ := (le_div_iff₀ (by linarith)).mp hRδ
  have hRMδ : R*M ≤ δ :=
    (mul_le_mul_of_nonneg_left (by linarith : M ≤ M+1) hR.le).trans hRM
  let A' (i j : Fin n) := nativeBallTopPullback z hR 2 (A i j)
  have hA'rep := fun i j => nativeBallTopPullback_ae z hR 2 (A i j)
  obtain ⟨D',hD'ell,hD'norm,hD'rep⟩ := exists_scaledBallCoefficientPullback z hR 2 D hDell hDnorm
  obtain ⟨v,hvbase,hvder⟩ := exists_scaledBallSobolevPullback z hR 2 u
  choose g hg hgb using (fun j : Fin n =>
    exists_actual_scaled_ball_vector_load_component z hR 2 (F j) (hf j))
  have heq := actual_vector_divergence_equation_scaled_ball z hR 2 A F u hu
    A' g v hA'rep hg hvder
  have hgδ (j : Fin n) : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 2),‖g j y‖ ≤ δ :=
    (hgb j).mono (fun _ hx => hx.trans hRMδ)
  have hD'sym : AESymmetricCoefficient D' := by
    intro i j
    have hh := (ae_comp_ballHomeomorph_iff z hR 2 _).mpr (hSym i j)
    filter_upwards [hD'rep i j,hD'rep j i,hh] with y hx hy hz
    rw [hx,hy,hz]
  have hvUpper : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 2),wkpBaseCoordinateCLM v y ≤ 1 := by
    have hh := (ae_comp_ballHomeomorph_iff z hR 2 _).mpr hupper
    filter_upwards [hvbase,hh] with y hy huy
    exact hy.trans_le huy
  have hvMatch (i j : Fin n) : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 2),
      k0 < wkpBaseCoordinateCLM v y → A' i j y=D' i j y := by
    have hcomp := (ae_comp_ballHomeomorph_iff z hR 2 _).mpr (hmatch i j)
    filter_upwards [hA'rep i j,hD'rep i j,hvbase,hcomp] with y hay hdy hvy hm hpos
    have hposx : k0 < wkpBaseCoordinateCLM u (ballHomeomorph z hR y) := by rwa [hvy] at hpos
    exact hay.trans ((hm hposx).trans hdy.symm)
  have h12 : ball (0 : E) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hrep1 := hvbase.filter_mono (ae_mono (Measure.restrict_mono h12 le_rfl))
  have hmeasure := native_scaledBall_predicate_real_measure z hR 1
    (wkpBaseCoordinateCLM u) (wkpBaseCoordinateCLM v) (fun t : ℝ => t ≤ k0)
    measurableSet_Iic (Lp.stronglyMeasurable _).measurable hrep1
  rw [mul_one] at hmeasure
  have hvLower : m ≤ (volume.restrict (ball (0 : E) 1)).real {x | wkpBaseCoordinateCLM v x ≤ k0} := by
    calc
      m = (R^n)⁻¹*(m*R^n) := by field_simp [pow_ne_zero n hR.ne']
      _ ≤ (R^n)⁻¹*(volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM u x ≤ k0} :=
        mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr (pow_nonneg hR.le n))
      _ = _ := hmeasure.symm
  have hUnit := hAlternative A' D' hD'norm hD'ell hD'sym g v heq hgδ hvUpper hvLower hvMatch
  have hrepHalf := hvbase.filter_mono (ae_mono (Measure.restrict_mono
    (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 2)) le_rfl))
  have hComp : ∀ᵐ y ∂volume.restrict (ball (0 : E) (1/2)),
      wkpBaseCoordinateCLM u (ballHomeomorph z hR y) ≤ τ := by
    filter_upwards [hUnit,hrepHalf] with y hy hrep
    rwa [hrep] at hy
  have hFinal := (ae_comp_ballHomeomorph_iff z hR (1/2) (fun x => wkpBaseCoordinateCLM u x ≤ τ)).mp hComp
  simpa only [show R*(1/2)=R/2 by ring] using hFinal


end WeightedCalderon.CriticalRegularity
