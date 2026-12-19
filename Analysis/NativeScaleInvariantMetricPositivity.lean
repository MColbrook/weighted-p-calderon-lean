module

public import NativeNegativeBallPullback
public import NativeMetricSmallMeasurePositivity
public import NativeMetricDivergenceTransport

/-!
# Actual radius-uniform positive collars from small lower-set measure

The actual native PDE, positive/full matrix structure, upper original
coefficient cap, comparison ellipticity and positive-level matching are
transported by the true affine graph pullback. The real lower-set measure
has exactly the inverse R^n Jacobian, and the actual matrix-load vector is R G.
A single threshold therefore precedes every centre and all 0<R<=1, with
smallness eta*R^n and target R/2. No lower bound for the full original
matrix or desired positivity certificate is supplied.
Matrix-load adaptation of the attributed source by Codex AI; reuse actual native change of
variables and the proved negative-strip metric-energy iteration.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_scale_invariant_native_metric_positivity {n : ℕ} [Fact (0 < n)]
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ M θ k0 k1 : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hθk : θ < k0) (hk0 : -1 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ η0 : ℝ, 0 < η0 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → R ≤ 1 →
      ∀ [hPhys : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R)],
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball z R),
      (∀ i j, ‖A i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      AESymmetricCoefficient A → AEPositiveSemidefiniteCoefficient A →
      ∀ (G : Fin n → DerivLp n 2 (ball z R)) (u : WkpSpaceOn n 1 2 (ball z R)),
      (∀ w : H10SpaceOn n (ball z R),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u w =
          -nativeMatrixBilinear A G (fun i => derivCoordCLM i w)) →
      (∀ i,∀ᵐ x ∂domainMeasure n (ball z R), ‖G i x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n (ball z R), -1 ≤ wkpBaseCoordinateCLM u x) →
      (∀ i j, ∀ᵐ x ∂domainMeasure n (ball z R),
        0 < wkpBaseCoordinateCLM (u-wkpConstant θ) x → A i j x=D i j x) →
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) ≤ η0*R^n →
      ∀ᵐ x ∂volume.restrict (ball z (R/2)), k0 ≤ wkpBaseCoordinateCLM u x := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : E) 1) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : E) zero_lt_one)
  obtain ⟨η0,hη0,hDrop⟩ := exists_small_lower_measure_metric_positive_bound_on_balls
    (W := ball (0 : E) 1) isBounded_ball hq2 hq hα hΛ hM
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1) hθk hk0 hkk hk1
  refine ⟨η0,hη0,?_⟩
  intro z R hR hR1 hPhys A D hAnorm hDell hs hApos G u hu hf hlower hmatch hsmall
  have hRaw := fun (g : DerivLp n ∞ (ball z (R*1))) =>
    (show ∃ g' : DerivLp n ∞ (ball (0 : E) 1),
      ((g' : E → ℝ) =ᵐ[domainMeasure n (ball 0 1)] fun y => g (ballHomeomorph z hR y)) ∧ ‖g'‖ ≤ ‖g‖ from
        ⟨nativeBallTopPullback z hR 1 g,nativeBallTopPullback_ae z hR 1 g,nativeBallTopPullback_norm_le z hR 1 g⟩)
  rw [mul_one] at hRaw
  choose A' hA'rep hA'norm using (fun i j => hRaw (A i j))
  choose D' hD'rep _hD'norm using (fun i j => hRaw (D i j))
  have hA'cap (i j : Fin n) : ‖A' i j‖ ≤ Λ := (hA'norm i j).trans (hAnorm i j)
  have hDPull := native_scaledBall_matrix_elliptic z hR 1
  rw [mul_one] at hDPull
  have hD'ell := hDPull D hDell D' hD'rep
  have hSPull := native_scaledBall_matrix_symmetric_positive z hR 1
  rw [mul_one] at hSPull
  obtain ⟨hA'sym,hA'pos⟩ := hSPull A hs hApos A' hA'rep
  have hUPull := exists_scaledBallSobolevPullback z hR 1
  rw [mul_one] at hUPull
  obtain ⟨v,hvbase,hvder⟩ := hUPull u
  have hGPull := exists_actual_scaled_ball_vector_load_component z hR 1
  rw [mul_one] at hGPull
  choose g hg hgb using (fun i : Fin n => hGPull (G i) (hf i))
  have hWPull := actual_matrix_divergence_equation_scaled_ball z hR 1
  rw [mul_one] at hWPull
  have heq := hWPull A G u hu A' g v hA'rep hg hvder
  have hgM : ∀ i,∀ᵐ y ∂domainMeasure n (ball (0 : E) 1), ‖g i y‖ ≤ M := by
    intro i
    exact (hgb i).mono (fun _ hx =>
      hx.trans ((mul_le_mul_of_nonneg_right hR1 hM).trans_eq (one_mul M)))
  have hvLower : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 1), -1 ≤ wkpBaseCoordinateCLM v y := by
    have hh := (ae_comp_ballHomeomorph_iff z hR 1 _).mpr (by simpa only [mul_one] using hlower)
    filter_upwards [hvbase,hh] with y hy huy
    exact huy.trans_eq hy.symm
  have hvMatch : ∀ i j, ∀ᵐ y ∂domainMeasure n (ball (0 : E) 1),
      0 < wkpBaseCoordinateCLM (v-wkpConstant θ) y → A' i j y=D' i j y := by
    intro i j
    have hsx0 := native_shifted_base_ae u θ
    change (∀ᵐ x ∂volume.restrict (ball z R),
      wkpBaseCoordinateCLM (u-wkpConstant θ) x=wkpBaseCoordinateCLM u x-θ) at hsx0
    have hsx := (ae_comp_ballHomeomorph_iff z hR 1
      (fun x => wkpBaseCoordinateCLM (u-wkpConstant θ) x=wkpBaseCoordinateCLM u x-θ)).mpr
        (by simpa only [mul_one] using hsx0)
    have hmx := (ae_comp_ballHomeomorph_iff z hR 1 _).mpr
      (by simpa only [mul_one] using hmatch i j)
    filter_upwards [hA'rep i j,hD'rep i j,hvbase,native_shifted_base_ae v θ,hsx,hmx]
      with y hAy hDy hvy hsy hsxy hmy hpos
    have hposx : 0 < wkpBaseCoordinateCLM (u-wkpConstant θ) (ballHomeomorph z hR y) := by
      rw [hsxy,← hvy]
      rwa [hsy] at hpos
    exact hAy.trans ((hmy hposx).trans hDy.symm)
  have hMeasure := native_scaledBall_sublevel_real_measure z hR 1
  rw [mul_one] at hMeasure
  have hvSmall : volume.real (ball (0 : E) 1 ∩ {y | wkpBaseCoordinateCLM v y < k1}) ≤ η0 := by
    calc
      _ = (R^n)⁻¹*volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := hMeasure u v hvbase k1
      _ ≤ (R^n)⁻¹*(η0*R^n) := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (pow_nonneg hR.le n))
      _ = η0 := by field_simp [pow_ne_zero n hR.ne']
  have hUnit := hDrop (ball (0 : E) 1) (subset_refl _) A' D' hA'cap hD'ell hA'sym hA'pos
    g v heq hgM hvLower hvMatch (0 : E) (subset_refl _) hvSmall
  have hvSmallRep := hvbase.filter_mono (ae_mono (Measure.restrict_mono
    (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1)) le_rfl))
  have hComp : ∀ᵐ y ∂volume.restrict (ball (0 : E) (1/2)),
      k0 ≤ wkpBaseCoordinateCLM u (ballHomeomorph z hR y) := by
    filter_upwards [hUnit,hvSmallRep] with y hy hrep
    rwa [hrep] at hy
  have hFinal := (ae_comp_ballHomeomorph_iff z hR (1/2) (fun x => k0 ≤ wkpBaseCoordinateCLM u x)).mp hComp
  simpa only [show R*(1/2)=R/2 by ring] using hFinal


end WeightedCalderon.CriticalRegularity
