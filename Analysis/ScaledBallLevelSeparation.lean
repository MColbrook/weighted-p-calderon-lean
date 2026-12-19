module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.StripEnergy
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.Ball

/-! Actual radius-uniform level separation on full Euclidean balls.
The true mean-subtracted Poincare theorem on balls has C(n,1)*R. Keeping
that factor, and the actual ball volume instead of adding one, gives a
literal R^2*volume(ball)^2 factor in squared H1 strip separation. Constants
precede every center, positive radius, arbitrary Sobolev state and pair of
levels. There is no PDE or assumed separation estimate.
Proof reuse: PDEAtlas Team, Apache2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi/LevelSeparation.lean and
StripEnergy.lean. New radius-explicit assembly and interfaces:
Codex AI. Mathlib actual L1/L2 and finite Cauchy-Schwarz
are used; no native computation or numerical oracle is involved. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

private theorem actual_measure_product_le_mean_deviation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A B : Set X} (v : X → ℝ) (a b m : ℝ)
    (hA : ∀ᵐ x ∂μ.restrict A,v x=a) (hB : ∀ᵐ x ∂μ.restrict B,v x=b)
    (hv : Integrable (fun x ↦ ‖v x-m‖) μ) :
    (b-a)*μ.real A*μ.real B≤2*μ.real univ*∫ x,‖v x-m‖ ∂μ := by
  have hI {S : Set X} {c : ℝ} (hS : ∀ᵐ x ∂μ.restrict S,v x=c) :
      μ.real S*‖c-m‖≤∫ x,‖v x-m‖ ∂μ := by
    rw [←smul_eq_mul,←setIntegral_const,
      ←integral_congr_ae (hS.mono fun _ hx ↦ congrArg (fun y ↦ ‖y-m‖) hx)]
    exact setIntegral_le_integral hv (.of_forall fun _ ↦ norm_nonneg _)
  have hIA := hI hA
  have hIB := hI hB
  have hAu := measureReal_mono (μ := μ) (subset_univ A)
  have hBu := measureReal_mono (μ := μ) (subset_univ B)
  have hpos : (0 : ℝ)≤∫ x,‖v x-m‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  calc
    _≤(‖a-m‖+‖b-m‖)*μ.real A*μ.real B := by
      gcongr
      simp only [Real.norm_eq_abs]
      linarith [le_abs_self (b-m),neg_abs_le (a-m)]
    _=μ.real B*(μ.real A*‖a-m‖)+μ.real A*(μ.real B*‖b-m‖) := by ring
    _≤μ.real univ*(∫ x,‖v x-m‖ ∂μ)+μ.real univ*(∫ x,‖v x-m‖ ∂μ) := by gcongr
    _=_ := by ring

 theorem exists_scaled_ball_level_separation_gradient {n : ℕ} [Fact (0 < n)] :
    ∃ C : ℝ,0<C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0<R →
      ∀ (U : WkpSpaceOn n 1 1 (ball z R)) (a b : ℝ),a≤b →
      (b-a)*(domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM U x≤a}*
        (domainMeasure n (ball z R)).real {x | b≤wkpBaseCoordinateCLM U x}≤
      C*R*(domainMeasure n (ball z R)).real univ*
        ∑ i : Fin n,∫ x in {x | a<wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<b},
          ‖wkpCoordinateCLM (singleDerivIndex n i) U x‖ ∂domainMeasure n (ball z R) := by
  obtain ⟨P,hP,hPoincare⟩ := exists_poincare_mean_ball (n := n) (p := 1)
  refine ⟨2*P,by positivity,?_⟩
  intro z R hR U a b hab
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hR)
  let μ := domainMeasure n (ball z R)
  let V := intervalTruncationOn (by norm_num) hab U
  let m := ⨍ x,wkpBaseCoordinateCLM V x ∂μ
  let E := {x | a<wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<b}
  have hU := (Lp.stronglyMeasurable (wkpBaseCoordinateCLM U)).measurable
  have hE : MeasurableSet E := (measurableSet_lt measurable_const hU).inter (measurableSet_lt hU measurable_const)
  have hbase : (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[μ]
      fun x ↦ min b (max a (wkpBaseCoordinateCLM U x)) := by
    have h := intervalTruncationOn_base_ae (by norm_num) hab U
    change (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[μ]
      fun x ↦ PDE.Analysis.Calculus.intervalTruncation a b (wkpBaseCoordinateCLM U x) at h
    simpa only [PDE.Analysis.Calculus.intervalTruncation_eq_min_max hab] using h
  have hA : ∀ᵐ x ∂μ.restrict {x | wkpBaseCoordinateCLM U x≤a},wkpBaseCoordinateCLM V x=a := by
    filter_upwards [hbase.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (measurableSet_le hU measurable_const)] with x hx hax
    rw [hx,max_eq_left hax,min_eq_right hab]
  have hB : ∀ᵐ x ∂μ.restrict {x | b≤wkpBaseCoordinateCLM U x},wkpBaseCoordinateCLM V x=b := by
    filter_upwards [hbase.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (measurableSet_le measurable_const hU)] with x hx hbx
    rw [hx,max_eq_right (hab.trans hbx),min_eq_left hbx]
  have hint : Integrable (fun x ↦ ‖wkpBaseCoordinateCLM V x-m‖) μ :=
    ((memLp_one_iff_integrable.mp (Lp.memLp (wkpBaseCoordinateCLM V))).sub (integrable_const m)).norm
  have hpm := hPoincare z R hR V
  rw [←eLpNorm_congr_ae (subtractMean_base_ae V),←Lp.norm_def] at hpm
  have hmean : (∫ x,‖wkpBaseCoordinateCLM V x-m‖ ∂μ)≤P*R*‖wkpGradientCLM V‖ := by
    exact ((integral_congr_ae ((subtractMean_base_ae V).fun_comp norm)).symm.trans
      (L1.norm_eq_integral_norm _).symm).trans_le hpm
  have hD (i : Fin n) : ‖wkpCoordinateCLM (singleDerivIndex n i) V‖=
      ∫ x in E,‖wkpCoordinateCLM (singleDerivIndex n i) U x‖ ∂μ := by
    rw [L1.norm_eq_integral_norm,←integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [intervalTruncationOn_derivative_indicator_ae (by norm_num) hab U i] with x hx
    change wkpCoordinateCLM (singleDerivIndex n i) V x=
      if x∈E then wkpCoordinateCLM (singleDerivIndex n i) U x else 0 at hx
    rw [hx]
    by_cases he : x∈E
    · simp only [ite_eq_left he,indicator_of_mem he]
    · simp only [ite_eq_right he,norm_zero,indicator_of_notMem he]
  have hgrad : ‖wkpGradientCLM V‖≤∑ i : Fin n,∫ x in E,‖wkpCoordinateCLM (singleDerivIndex n i) U x‖ ∂μ :=
    (wkpGradientCLM_norm_le_sum V).trans_eq (Finset.sum_congr rfl fun i _ ↦ hD i)
  have hJ := hmean.trans (mul_le_mul_of_nonneg_left hgrad (mul_nonneg hP.le hR.le))
  have hI := actual_measure_product_le_mean_deviation μ (wkpBaseCoordinateCLM V) a b m hA hB hint
  refine hI.trans ((mul_le_mul_of_nonneg_left hJ (by positivity : 0≤2*μ.real univ)).trans_eq ?_)
  ring

 theorem exists_scaled_ball_level_separation_energy {n : ℕ} [Fact (0 < n)] :
    ∃ C : ℝ,0<C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0<R →
      ∀ (U : WkpSpaceOn n 1 2 (ball z R)) (a b : ℝ),a≤b →
      (b-a)^2*((domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM U x≤a})^2*
        ((domainMeasure n (ball z R)).real {x | b≤wkpBaseCoordinateCLM U x})^2≤
      C*R^2*((domainMeasure n (ball z R)).real univ)^2*
        (∑ i : Fin n,∫ x in {x | a<wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<b},
          (wkpCoordinateCLM (singleDerivIndex n i) U x)^2 ∂domainMeasure n (ball z R))*
        (domainMeasure n (ball z R)).real {x | a<wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<b} := by
  obtain ⟨P,hP,hsep⟩ := exists_scaled_ball_level_separation_gradient (n := n)
  refine ⟨P^2*n,mul_pos (sq_pos_of_pos hP) (Nat.cast_pos.mpr Fact.out),?_⟩
  intro z R hR U a b hab
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hR)
  let μ := domainMeasure n (ball z R)
  let V := lowerExponentOfFiniteMeasure (by norm_num : (1 : ENNReal)≤2) U
  have hbase : (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[μ] wkpBaseCoordinateCLM U :=
    lowerExponentOfFiniteMeasure_apply_ae (by norm_num) U (baseIndex n 1)
  have hderiv (i : Fin n) : (wkpCoordinateCLM (singleDerivIndex n i) V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[μ]
      wkpCoordinateCLM (singleDerivIndex n i) U :=
    lowerExponentOfFiniteMeasure_apply_ae (by norm_num) U (singleDerivIndex n i)
  let E := {x | a<wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x<b}
  have hlevel (p : ℝ → Prop) : μ.real {x | p (wkpBaseCoordinateCLM V x)}=
      μ.real {x | p (wkpBaseCoordinateCLM U x)} := measureReal_congr (hbase.preimage {t | p t})
  have hstrip (i : Fin n) :
      (∫ x in {x | a<wkpBaseCoordinateCLM V x ∧ wkpBaseCoordinateCLM V x<b},
        ‖wkpCoordinateCLM (singleDerivIndex n i) V x‖ ∂μ)=
      ∫ x in E,‖wkpCoordinateCLM (singleDerivIndex n i) U x‖ ∂μ :=
    (setIntegral_congr_set (hbase.preimage {t : ℝ | a<t ∧ t<b})).trans
      (integral_congr_ae (((hderiv i).filter_mono (ae_mono Measure.restrict_le_self)).fun_comp norm))
  have hs := hsep z R hR V a b hab
  change (b-a)*μ.real _*μ.real _≤P*R*μ.real univ*∑ i : Fin n,∫ x in _,
    ‖wkpCoordinateCLM (singleDerivIndex n i) V x‖ ∂μ at hs
  rw [hlevel (·≤a),hlevel (b≤·)] at hs
  simp_rw [hstrip] at hs
  have hcs (i : Fin n) : (∫ x in E,‖wkpCoordinateCLM (singleDerivIndex n i) U x‖ ∂μ)^2≤
      (∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) U x)^2 ∂μ)*μ.real E := by
    have ht := integral_abs_mul_le_sqrt_integral_sq
      ((Lp.memLp (wkpCoordinateCLM (singleDerivIndex n i) U)).restrict E)
      (memLp_const (μ := μ.restrict E) (p := 2) (1 : ℝ))
    simp only [mul_one,one_pow,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ] at ht
    have ht' := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) ht 2
    rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),Real.sq_sqrt ENNReal.toReal_nonneg] at ht'
  have hsum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun (i : Fin n) _ ↦ integral_nonneg (μ := μ.restrict E) fun x ↦ sq_nonneg (wkpCoordinateCLM (singleDerivIndex n i) U x))
    (fun (_i : Fin n) _ ↦ (measureReal_nonneg : 0≤μ.real E)) (fun i _ ↦ hcs i)
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hsum
  have hs2 := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) measureReal_nonneg) measureReal_nonneg) hs 2
  simp only [mul_pow] at hs2
  have ht := hs2.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤P^2*R^2*(μ.real univ)^2))
  exact ht.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
