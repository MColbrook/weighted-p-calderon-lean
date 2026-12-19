module

public import NativeVectorPrimitiveSmallMeasure
public import NativePrimitivePullback
public import InteriorVectorBallPullback

/-!
# Radius-uniform genuine positivity from actual bounded H1 primitives

The actual native PDE and lower ellipticity are transported to the unit
ball by genuine affine H1/infinity pullbacks. The actual scalar load is
R^2*f and the genuine primitive drift is R*beta; bounded primitives keep
their cap without a radius factor. Exact real lower-set measures have
the inverse R^n Jacobian. Thus one threshold precedes every centre and
0<R<=1, with smallness eta*R^n and target R/2. No derivative-matrix upper
bound, scaled equation or desired positivity certificate is supplied.
Author: Codex AI; reused actual native affine and
small-lower-set proofs retain their upstream attributions.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal InnerProductSpace Sobolev Distributions Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_scale_invariant_native_vector_primitive_positivity {n : ℕ} [Fact (0 < n)]
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Cp M B k0 k1 : ℝ} (hα : 0 < α) (hCp : 0 ≤ Cp) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hk0 : -1 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ η0 : ℝ,0 < η0 ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ 1 →
      ∀ [hPhys : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R)],
      ∀ A : Fin n → Fin n → DerivLp n ∞ (ball z R),AEUniformlyElliptic A α →
      ∀ (F : Fin n → DerivLp n 2 (ball z R)) (u : WkpSpaceOn n 1 2 (ball z R)),
      (∀ v : H10SpaceOn n (ball z R),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n (ball z R),‖F j x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n (ball z R),-1 ≤ wkpBaseCoordinateCLM u x) →
      ∀ (H : Fin n → WkpSpaceOn n 1 2 (ball z R)) (β : DerivLp n ∞ (ball z R)) (k : Fin n),‖β‖ ≤ B →
      (∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
        wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i)) →
      (∀ i,∀ᵐ x ∂domainMeasure n (ball z R),‖wkpBaseCoordinateCLM (H i) x‖ ≤ Cp) →
      volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) ≤ η0*R^n →
      ∀ᵐ x ∂volume.restrict (ball z (R/2)),k0 ≤ wkpBaseCoordinateCLM u x := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : E) 1) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : E) zero_lt_one)
  obtain ⟨η0,hη0,hDrop⟩ := exists_vector_primitive_small_lower_measure_positive_bound_on_balls
    (W := ball (0 : E) 1) isBounded_ball hq2 hq hα hCp hM hB
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1) hk0 hkk hk1
  refine ⟨η0,hη0,?_⟩
  intro z R hR hR1 hPhys A hA F u hu hf hlower H β k hβ hRow hH hsmall
  have hRaw := fun (g : DerivLp n ∞ (ball z (R*1))) =>
    (show ∃ g' : DerivLp n ∞ (ball (0 : E) 1),
      ((g' : E → ℝ) =ᵐ[domainMeasure n (ball 0 1)] fun y => g (ballHomeomorph z hR y)) ∧ ‖g'‖ ≤ ‖g‖ from
        ⟨nativeBallTopPullback z hR 1 g,nativeBallTopPullback_ae z hR 1 g,nativeBallTopPullback_norm_le z hR 1 g⟩)
  rw [mul_one] at hRaw
  choose A' hA'rep _hA'norm using (fun i j => hRaw (A i j))
  have hAPull := native_scaledBall_matrix_elliptic z hR 1
  rw [mul_one] at hAPull
  have hA'ell := hAPull A hA A' hA'rep
  have hUPull := exists_scaledBallSobolevPullback z hR 1
  rw [mul_one] at hUPull
  obtain ⟨v,hvbase,hvder⟩ := hUPull u
  have hFPull := exists_actual_scaled_ball_vector_load_component z hR 1
  rw [mul_one] at hFPull
  choose g hg hgb using (fun j : Fin n => hFPull (F j) (hf j))
  have hWPull := actual_vector_divergence_equation_scaled_ball z hR 1
  rw [mul_one] at hWPull
  have heq := hWPull A F u hu A' g v hA'rep hg hvder
  have hgM : ∀ j,∀ᵐ y ∂domainMeasure n (ball (0 : E) 1),‖g j y‖ ≤ M := by
    intro j
    exact (hgb j).mono (fun _ hx =>
      hx.trans ((mul_le_mul_of_nonneg_right hR1 hM).trans_eq (one_mul M)))
  have hvLower : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 1),-1 ≤ wkpBaseCoordinateCLM v y := by
    have hh := (ae_comp_ballHomeomorph_iff z hR 1 _).mpr (by simpa only [mul_one] using hlower)
    filter_upwards [hvbase,hh] with y hy huy
    exact huy.trans_eq hy.symm
  have hHPull := exists_actual_scaledBall_primitive_pullback z hR 1
  rw [mul_one] at hHPull
  obtain ⟨H',β',hβ'cap,hH'cap,hRow'⟩ := hHPull A u H β k hRow Cp hH A' v hA'rep hvder
  have hβ'B : ‖β'‖ ≤ B := by
    calc
      _ ≤ R*‖β‖ := hβ'cap
      _ ≤ 1*‖β‖ := mul_le_mul_of_nonneg_right hR1 (norm_nonneg β)
      _ ≤ B := by simpa only [one_mul] using hβ
  have hMeasure := native_scaledBall_sublevel_real_measure z hR 1
  rw [mul_one] at hMeasure
  have hvSmall : volume.real (ball (0 : E) 1 ∩ {y | wkpBaseCoordinateCLM v y < k1}) ≤ η0 := by
    calc
      _ = (R^n)⁻¹*volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := hMeasure u v hvbase k1
      _ ≤ (R^n)⁻¹*(η0*R^n) := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (pow_nonneg hR.le n))
      _ = η0 := by field_simp [pow_ne_zero n hR.ne']
  have hUnit := hDrop (ball (0 : E) 1) (subset_refl _) A' hA'ell g v heq hgM hvLower
    H' β' k hβ'B hRow' hH'cap (0 : E) (subset_refl _) hvSmall
  have hvSmallRep := hvbase.filter_mono (ae_mono (Measure.restrict_mono
    (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1)) le_rfl))
  have hComp : ∀ᵐ y ∂volume.restrict (ball (0 : E) (1/2)),
      k0 ≤ wkpBaseCoordinateCLM u (ballHomeomorph z hR y) := by
    filter_upwards [hUnit,hvSmallRep] with y hy hrep
    rwa [hrep] at hy
  have hFinal := (ae_comp_ballHomeomorph_iff z hR (1/2) (fun x => k0 ≤ wkpBaseCoordinateCLM u x)).mp hComp
  simpa only [show R*(1/2)=R/2 by ring] using hFinal


end WeightedCalderon.CriticalRegularity
