module
public import InteriorVectorSobolevMeasure
public import NativeUpperTruncation
public import NativeSuperlevelRestriction
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs

/-! Actual upper-level gradient energy from the TRUE vector divergence PDE.
One fixed compact cutoff and actual hard-tail graph yield the literal inner-ball
gradient estimate G*((1-k)^2+M^2)*volume(double ball). No scalar load derivative
or Hessian-log estimate enters. Codex AI; attributed NativeUpperBallGradient
actual coordinate/integral argument and the checked vector Caccioppoli proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_vector_upper_level_ball_gradient_energy
    {n : ℕ} [Fact (0 < n)] {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ G : ℝ,0 < G ∧
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
      (∀ i j,‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α → AESymmetricCoefficient D →
      ∀ (F : Fin n → DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2))
        (u : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2)),
      (∀ v : H10SpaceOn n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ M : ℝ,0 ≤ M →
      (∀ j,∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),‖F j x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        wkpBaseCoordinateCLM u x ≤ 1) →
      ∀ k : ℝ,0 ≤ k → k < 1 →
      (∀ i j,∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        k < wkpBaseCoordinateCLM u x → A i j x=D i j x) →
      (∑ i : Fin n,∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        {x | k < wkpBaseCoordinateCLM u x},
        (wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤
          G*((1-k)^2+M^2)*
            (domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2)).real Set.univ := by
  let Euc := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : Euc) 2) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : Euc)
      (by norm_num : (0:ℝ)<2))
  letI : IsFiniteMeasure (domainMeasure n (ball (0 : Euc) 2)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨D0,hD0,hCutoffs⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := n)
  obtain ⟨η,hη,hOne,hη01,hηD⟩ := hCutoffs (0 : Euc) 1 2 zero_lt_one (by norm_num)
  have hDerivative (x : Euc) (hx : x ∈ ball (0 : Euc) 1) (i : Fin n) :
      PDE.iteratedPartialDeriv [i] η.toFun x=0 := by
    have hGerm : η.toFun =ᶠ[nhds x] fun _ => (1:ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hOne y (ball_subset_closedBall hy)
    change fderiv ℝ η.toFun x (EuclideanSpace.single i 1)=0
    have hFD := (hGerm.fderiv (𝕜 := ℝ)).self_of_nhds
    have hZero : fderiv ℝ η.toFun x=0 := by simpa only [fderiv_const_apply] using hFD
    rw [hZero]
    rfl
  let C0 := (16*α*(n:ℝ)^2*Λ+6*α^2)*n*D0^2
  let G := (C0+24*n+1)/α^2
  have hC0 : 0 ≤ C0 := by dsimp only [C0];positivity
  have hG : 0 < G := by dsimp only [G];positivity
  refine ⟨G,hG,?_⟩
  intro A D hDnorm hDell hSym F u hEq M hM hF hupper k hk hk1 hMatch
  let μ := domainMeasure n (ball (0 : Euc) 2)
  let U := u-wkpConstant k
  let T := nativeUpperTruncation u k
  let S := cutoffCLM η T
  let E := ball (0 : Euc) 1 ∩ {x | k < wkpBaseCoordinateCLM u x}
  let e := μ.real {x | k < wkpBaseCoordinateCLM u x}
  have hE : MeasurableSet E := isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)
  have hE2 : E ⊆ ball (0 : Euc) 2 :=
    inter_subset_left.trans (ball_subset_ball (by norm_num))
  have hMeasure : μ.restrict E=volume.restrict E := by
    change (volume.restrict (ball (0 : Euc) 2)).restrict E=_
    rw [Measure.restrict_restrict hE,inter_eq_left.mpr hE2]
  have hCoord (i : Fin n) : (∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤
      ‖wkpCoordinateCLM (singleDerivIndex n i) S‖^2 := by
    let X := wkpCoordinateCLM (singleDerivIndex n i) S
    have hRep : ∀ᵐ x ∂μ,x ∈ E → X x=wkpCoordinateCLM (singleDerivIndex n i) u x := by
      filter_upwards [cutoffCLM_singleDeriv_apply_ae η T i,
        nativeUpperTruncation_derivative_ae u k i] with x hx htx hxe
      change X x=η.toFun x*wkpCoordinateCLM (singleDerivIndex n i) T x+
        PDE.iteratedPartialDeriv [i] η.toFun x*wkpBaseCoordinateCLM T x at hx
      have hPos : k < wkpBaseCoordinateCLM u x := hxe.2
      rw [hx,htx,ite_eq_left hPos,hOne x (ball_subset_closedBall hxe.1),
        hDerivative x hxe.1 i,one_mul,zero_mul,add_zero]
    calc
      _ = ∫ x in E,(X x)^2 ∂μ := by
        rw [←hMeasure]
        apply integral_congr_ae
        filter_upwards [hRep.filter_mono (ae_mono Measure.restrict_le_self),
          ae_restrict_mem hE] with x hx hxe
        exact congrArg (fun t : ℝ => t^2) (hx hxe).symm
      _ ≤ ∫ x,(X x)^2 ∂μ :=
        setIntegral_le_integral (Lp.memLp X).integrable_sq (.of_forall fun _ => sq_nonneg _)
      _ = _ := (Lp.norm_sq_eq_integral_sq X).symm
  have hGradient : (∑ i : Fin n,∫ x in E,
      (wkpCoordinateCLM (singleDerivIndex n i) u x)^2) ≤ ‖wkpGradientCLM S‖^2 := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hCoord i)
    exact hh.trans_eq (Lp.norm_euclideanTuple_sq _).symm
  have hEqU : ∀ v : H10SpaceOn n (ball (0 : Euc) 2),
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U v =
        -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ) := by
    simpa only [one_smul] using actual_vector_divergence_affine_normalization A F u hEq 1 k
  have hMatchU : ∀ i j,∀ᵐ x ∂μ,
      0 < wkpBaseCoordinateCLM U x → A i j x=D i j x := by
    intro i j
    filter_upwards [native_shifted_base_ae u k,hMatch i j] with x hx hm hp
    exact hm (by rw [hx] at hp;linarith only [hp])
  have hD0bound : ∀ x,‖fderiv ℝ η.toFun x‖ ≤ D0 := by
    simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using hηD
  have he := actual_interior_positive_vector_caccioppoli A D hDell hSym F U hEqU hMatchU
    η hη hη01 Set.univ MeasurableSet.univ (measure_ne_top μ Set.univ)
    (subset_univ _) D0 hD0.le hD0bound (fun _ => M) (fun _ => hM) hF
  change α^2*‖wkpGradientCLM S‖^2 ≤
    (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*D0^2*
      (∫ x in Set.univ,‖wkpBaseCoordinateCLM T x‖^2 ∂μ)+
        24*(∑ _j : Fin n,M^2)*μ.real (Set.univ ∩
          {x | 0 < wkpBaseCoordinateCLM U x}) at he
  rw [setIntegral_univ,←real_L2_norm_sq_integral,Set.univ_inter] at he
  rw [native_shifted_superlevel_measure_identity u k] at he
  have hSum : (∑ i : Fin n,∑ j : Fin n,‖D i j‖) ≤ (n:ℝ)^2*Λ :=
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hDnorm i j))).trans_eq
      (by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul];ring)
  have hCoeff :
      (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*D0^2 ≤ C0 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg D0)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    have hh := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 16*α)
    dsimp only [C0] at *
    nlinarith only [hh]
  have hTail := (native_superlevel_tail_norm_of_upper_bound u 1 k hk1.le hupper).2
  have hFirst :
      (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*D0^2*
        ‖wkpBaseCoordinateCLM T‖^2 ≤ C0*((1-k)^2*e) :=
    mul_le_mul hCoeff hTail (sq_nonneg _) hC0
  have hRaw : α^2*‖wkpGradientCLM S‖^2 ≤ (C0*(1-k)^2+24*n*M^2)*e := by
    refine he.trans ((add_le_add hFirst le_rfl).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    ring
  have hBound : (C0*(1-k)^2+24*n*M^2)*e ≤
      (C0+24*n+1)*((1-k)^2+M^2)*μ.real Set.univ := by
    have heTotal : e ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
    have hFactor : C0*(1-k)^2+24*n*M^2 ≤ (C0+24*n+1)*((1-k)^2+M^2) := by
      nlinarith only [mul_nonneg hC0 (sq_nonneg M),
        mul_nonneg (show 0 ≤ 24*(n:ℝ) by positivity) (sq_nonneg (1-k)),
        sq_nonneg M,sq_nonneg (1-k)]
    exact mul_le_mul hFactor heTotal measureReal_nonneg (by positivity)
  calc
    _ ≤ ‖wkpGradientCLM S‖^2 := hGradient
    _ ≤ ((C0+24*n+1)*((1-k)^2+M^2)*μ.real Set.univ)/α^2 :=
      (le_div_iff₀ (sq_pos_of_pos hα)).mpr (by nlinarith only [hRaw.trans hBound])
    _ = _ := by dsimp only [G,μ];ring

end WeightedCalderon.CriticalRegularity
