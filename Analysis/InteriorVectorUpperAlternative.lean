module

public import InteriorVectorHighLevels
public import InteriorVectorSmallMeasureUpper
public import NativeEquationScaling

/-! True inhomogeneous interior second De Giorgi alternative for bounded
VECTOR divergence loads. One load threshold and strict upper-drop factor
precede every actual native weak state and coefficient. Finite strip counting
and a TRUE affine state/load normalization remove circular level dependence.
Codex AI; attributed NativeInhomogeneousUpperAlternative, pinned PDEAtlas
De Giorgi and Mathlib real graph/measure proofs. No scalarized load derivative. -/
@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_actual_vector_upper_alternative
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ m k0 : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hm : 0 < m)
    (hk0 : 0 ≤ k0) (hk01 : k0 < 1) :
    ∃ δ τ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ k0 < τ ∧ τ < 1 ∧
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
      (∀ i j,‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α → AESymmetricCoefficient D →
      ∀ (F : Fin n → DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2))
        (u : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2)),
      (∀ v : H10SpaceOn n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),‖F j x‖ ≤ δ) →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),wkpBaseCoordinateCLM u x ≤ 1) →
      m ≤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real
        {x | wkpBaseCoordinateCLM u x ≤ k0} →
      (∀ i j,∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        k0 < wkpBaseCoordinateCLM u x → A i j x=D i j x) →
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1/2)),
        wkpBaseCoordinateCLM u x ≤ τ := by
  let Euc := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : Euc) 2) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : Euc) (by norm_num))
  letI : IsFiniteMeasure (domainMeasure n (ball (0 : Euc) 2)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨η,hη,hDrop⟩ := exists_small_measure_actual_vector_upper_bound_on_balls
    (W := ball (0 : Euc) 2) isBounded_ball hq2 hq hα hΛ (M := 1) (by norm_num)
    (r := 1/2) (R := 1) (by norm_num) (by norm_num)
    (k0 := 0) (k1 := 1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ,k,hδ,hk,hk1,hδheight,hHigh⟩ :=
    exists_actual_vector_high_level_with_small_measure (n := n) hα hΛ hm hη hk0 hk01
  have hh : 0 < 1-k := sub_pos.mpr hk1
  have hkNonneg : 0 ≤ k := hk0.trans hk
  refine ⟨δ,(1+k)/2,hδ,hδheight.trans (by linarith),by linarith,by linarith,?_⟩
  intro A D hDnorm hDell hSym F u hu hf hupper hlower hmatch
  let v : WkpSpaceOn n 1 2 (ball (0 : Euc) 2) := (1/(1-k)) • (u-wkpConstant k)
  let g (j : Fin n) : DerivLp n 2 (ball (0 : Euc) 2) := (1/(1-k)) • F j
  have hv : ∀ w : H10SpaceOn n (ball (0 : Euc) 2),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) v w =
        -(∑ j,⟪g j,derivCoordCLM j w⟫_ℝ) :=
    actual_vector_divergence_affine_normalization A F u hu (1/(1-k)) k
  have hbase : ∀ᵐ x ∂domainMeasure n (ball (0 : Euc) 2),
      wkpBaseCoordinateCLM v x=(wkpBaseCoordinateCLM u x-k)/(1-k) := by
    filter_upwards [native_state_smul_base_ae (u-wkpConstant k) (1/(1-k)),
      native_shifted_base_ae u k] with x hx hy
    change wkpBaseCoordinateCLM v x=_ at hx
    rw [hx,hy]
    ring
  have hg (j : Fin n) : ∀ᵐ x ∂domainMeasure n (ball (0 : Euc) 2),‖g j x‖ ≤ 1 := by
    filter_upwards [Lp.coeFn_smul (1/(1-k)) (F j),hf j] with x hx hfx
    change g j x=(1/(1-k)) • F j x at hx
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hh)]
    calc
      (1/(1-k))*‖F j x‖ ≤ (1/(1-k))*δ :=
        mul_le_mul_of_nonneg_left hfx (one_div_nonneg.mpr hh.le)
      _ ≤ 1 := by rw [one_div_mul_eq_div]; exact (div_le_iff₀ hh).mpr (by simpa only [one_mul] using hδheight)
  have hvUpper : ∀ᵐ x ∂domainMeasure n (ball (0 : Euc) 2),wkpBaseCoordinateCLM v x ≤ 1 := by
    filter_upwards [hbase,hupper] with x hx hux
    rw [hx]
    exact (div_le_iff₀ hh).mpr (by linarith)
  have hm (t : ℝ) (ht : 0 ≤ t) (_ : t ≤ 1/2) (i j : Fin n) :
      ∀ᵐ x ∂domainMeasure n (ball (0 : Euc) 2),
        0 < wkpBaseCoordinateCLM (v-wkpConstant t) x → A i j x=D i j x := by
    filter_upwards [native_shifted_base_ae v t,hbase,hmatch i j] with x hx hy hmatchx hpos
    have hvpos : 0 < wkpBaseCoordinateCLM v x := by rw [hx] at hpos; linarith
    have huk : k < wkpBaseCoordinateCLM u x := by
      rw [hy] at hvpos
      exact sub_pos.mp ((div_pos_iff_of_pos_right hh).mp hvpos)
    exact hmatchx (hk.trans_lt huk)
  have hHighMeasure := hHigh A D hDnorm hDell hSym F u hu hf hupper hlower hmatch
  have h12 : ball (0 : Euc) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hsmall : volume.real (ball (0 : Euc) 1 ∩ {x | 0 < wkpBaseCoordinateCLM v x}) ≤ η := by
    have heq : {x | 0 < wkpBaseCoordinateCLM v x} =ᵐ[volume.restrict (ball (0 : Euc) 1)]
        {x | k < wkpBaseCoordinateCLM u x} := by
      filter_upwards [hbase.filter_mono (ae_mono (domainMeasure_le h12))] with x hx
      apply propext
      change (0 < wkpBaseCoordinateCLM v x) ↔ (k < wkpBaseCoordinateCLM u x)
      rw [hx,div_pos_iff_of_pos_right hh,sub_pos]
    have hreal := (measureReal_congr heq).le.trans hHighMeasure
    change ((volume.restrict (ball (0 : Euc) 1)) _).toReal ≤ η at hreal
    rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hreal
    change (volume (ball (0 : Euc) 1 ∩ {x | 0 < wkpBaseCoordinateCLM v x})).toReal ≤ η
    simpa only [inter_comm] using hreal
  have hvDrop := hDrop (ball (0 : Euc) 2) (Subset.refl _) A D hDnorm hDell hSym g v hv hg hvUpper hm
    (0 : Euc) h12 hsmall
  have hhalf : ball (0 : Euc) (1/2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  filter_upwards [hvDrop,hbase.filter_mono (ae_mono (domainMeasure_le hhalf))] with x hx hy
  rw [hy] at hx
  have hmul := (div_le_iff₀ hh).mp hx
  linarith


end WeightedCalderon.CriticalRegularity
