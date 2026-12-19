module
public import FirstLogJetCappedNormalizedSystem
public import FirstLogCappedMatrixLoadLift
public import NativeScaleInvariantMetricPositivity
public import NativeMetricLoadLinearity
public import CappedFullNativeStructure
public import CappedRelativeLevelAgreement

/-! Actual degenerate capped PDE lower-set positivity with FIRST log jets.
The genuine derivative forcing is identified with A times an explicitly bounded
native vector. Positive-metric cutoff energy therefore uses no false global
lower eigenvalue. The actual relative clipped tensor supplies ellipticity only
on the true positive derivative strip. One lower-set threshold precedes every
coefficient, domain, local amplitude, cap and weak state.
Only |b| and ||Db|| on V enter quantitative constants. The genuine mu<=B local
gradient cap remains input. Reuse: attributed first-log actual system, radial
load lift, native metric iteration and coefficient restriction; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

theorem exists_first_log_uniform_degenerate_capped_positive_collar
    {n : ℕ} [Fact (0 < n)]
    (p θ B J0 J1 : ℝ) (hp2 : 2 ≤ p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hk0 : -1 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ η0 : ℝ,0 < η0 ∧
      ∀ {Ω V : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
      [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ μ) →
      ∃ W : WkpSpaceOn n 2 2 V,
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ 1 →
          ball z R ⊆ V →
          volume.real (ball z R ∩ {x |
            wkpBaseCoordinateCLM ((s/μ) • partialDerivCLM k W) x < k1}) ≤ η0*R^n →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),
            k0 ≤ wkpBaseCoordinateCLM ((s/μ) • partialDerivCLM k W) x := by
  have hp : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨α,Λ,Mraw,α0,hα,hΛ,hMraw,hα0,hSystem⟩ :=
    exists_first_log_jet_uniform_actual_capped_divergence_system
      p θ B J0 J1 hp hθ hθ1 hJ1
  let ΛFull := Real.exp J0*max 1 (p-1)
  have hΛFull : 0 < ΛFull := mul_pos (Real.exp_pos _)
    (zero_lt_one.trans_le (le_max_left _ _))
  let M := J1/min 1 (p-1)
  have hm : 0 < min 1 (p-1) := lt_min zero_lt_one (by linarith)
  have hM : 0 ≤ M := div_nonneg hJ1 hm.le
  obtain ⟨η0,hη0,hPositive⟩ := exists_scale_invariant_native_metric_positivity
    hq2 hq hα hΛFull.le hM hθk hk0 hkk hk1
  refine ⟨η0,hη0,?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 μ ε L hμ hμB hε hL U hweak hcap
  obtain ⟨W,A,D,F,hW,hA,hD,hDnorm,hDell,hF,hFbound,hEq,hSigned⟩ :=
    hSystem hΩ hΩb hV.isOpen hVc hVΩ b hb hbc hb0 hb1 μ ε L hμ hμB hε hL U hweak hcap
  have hVb : Bornology.IsBounded V := hVc.isBounded.subset subset_closure
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hcapW : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ μ := by
    have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
        wkpGradientCLM U := by
      rw [hW]
      exact wkpGradientCLM_restrictCLM_ae hV.isOpen.measurableSet
        (subset_closure.trans hVΩ) U
    filter_upwards [hgrad,hcap] with x hx hcx
    simpa only [hx] using hcx
  obtain ⟨hSymRaw,hApos⟩ := normalized_capped_native_symmetric_nonnegative p μ ε L hp hε hLp
    (fun x => Real.exp (b x))
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (.of_forall fun x => (Real.exp_pos _).le) A hA
  have hSym : AESymmetricCoefficient A := by intro i j;exact hSymRaw.mono (fun _ hx => hx i j)
  have hAupper : ∀ i j,‖A i j‖ ≤ ΛFull := by
    apply normalized_capped_native_global_upper_of_two_le p μ ε L (Real.exp J0)
      hp2 hε hLp (Real.exp_pos _).le
      (fun x => Real.exp (b x))
      (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ?_ hcapW A hA
    filter_upwards [ae_restrict_mem hV.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb0 x hx))
  obtain ⟨G,hG,hGcap,hFrow⟩ := exists_actual_first_log_capped_matrix_load_lift
    hV.isOpen hVb p μ ε L J1 hp hμ.le hε hLp hJ1 b hb hb1
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (Lp.aestronglyMeasurable _) hcapW A F hA hF
  have hMatrixEq (k : Fin n) : ∀ w : H10SpaceOn n V,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (partialDerivCLM k W) w =
        -nativeMatrixBilinear A (G k) (fun i => derivCoordCLM i w) := by
    intro w
    simpa only [hFrow,nativeMatrixLoad_pairing] using hEq k w
  refine ⟨W,hW,?_⟩
  intro s hs k z R hR hR1 hz hsmall
  obtain ⟨hEqS,hState,hLoad⟩ := hSigned s hs k
  let u := (s/μ) • partialDerivCLM k W
  let Gs := fun i => (s/μ) • G k i
  have hEqMetric := actual_matrix_divergence_equation_state_smul A (G k)
    (partialDerivCLM k W) (hMatrixEq k) (s/μ)
  have hGs (i : Fin n) : ∀ᵐ x ∂domainMeasure n V,‖Gs i x‖ ≤ M :=
    native_signed_load_normalized_bound (G k i) μ s M hμ hs (hGcap k i)
  have hBasePartial : wkpBaseCoordinateCLM (partialDerivCLM k W) =
      wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
    simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
      derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_singleDerivIndex]
    rfl
  have hComponent : (wkpBaseCoordinateCLM u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x =>
        (s/μ)*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k := by
    filter_upwards [native_state_smul_base_ae (partialDerivCLM k W) (s/μ),
      wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with x hx hRow
    rw [hx,hBasePartial]
    exact congrArg (fun t : ℝ => (s/μ)*t) (hRow k).symm
  have hMatch := capped_relative_coefficients_agree_on_signed_normalized_superlevel
    p μ ε L θ α0 θ s hμ le_rfl hs (fun x => Real.exp (b x))
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    u k hComponent hcapW A D hA hD
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hR)
  let a := fun i j => restrictDerivLp hz (A i j)
  let d := fun i j => restrictDerivLp hz (D i j)
  let g := fun i => restrictDerivLp hz (Gs i)
  let v := restrictCLM isOpen_ball.measurableSet hz u
  have ha (i j : Fin n) : ‖a i j‖ ≤ ΛFull :=
    (norm_restrictDerivLp_le hz _).trans (hAupper i j)
  have heqv := actual_matrix_divergence_equation_restrict hV.isOpen isOpen_ball hz A Gs u hEqMetric
  have hg : ∀ i,∀ᵐ x ∂domainMeasure n (ball z R),‖g i x‖ ≤ M := by
    intro i
    filter_upwards [restrictDerivLp_apply_ae hz (Gs i),
      (hGs i).filter_mono (ae_mono (Measure.restrict_mono hz le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hLowerState : ∀ᵐ x ∂domainMeasure n V,-1 ≤ wkpBaseCoordinateCLM u x :=
    hState.mono (fun _ hx => (abs_le.mp hx).1)
  have hv := native_restricted_lower_bound isOpen_ball.measurableSet hz u (-1) hLowerState
  have hvMatch := native_restricted_coefficient_match hz u θ A D hMatch
  have hvSmall : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) ≤ η0*R^n := by
    have hm0 := native_restricted_base_predicate_real_measure
      isOpen_ball.measurableSet hz u (fun t => t < k1) Set.univ
    have hr : (domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM v x < k1} =
        volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
      simpa only [Set.univ_inter,Set.inter_univ] using hm0
    change ((volume.restrict (ball z R)) _).toReal=_ at hr
    rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hr
    have he : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) =
        volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
      change (volume (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1})).toReal=_
      simpa only [inter_comm] using hr
    exact he.trans_le hsmall
  have hFinal := hPositive z R hR hR1 a d ha (hDell.restrict hz)
    (native_restricted_matrix_symmetric hz A hSym)
    (native_restricted_matrix_positive hz A hApos)
    g v heqv hg hv hvMatch hvSmall
  have hbase := restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  filter_upwards [hFinal,hbase.filter_mono
    (ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith : R/2 ≤ R)) le_rfl))]
    with x hx heqx
  exact hx.trans_eq heqx

end WeightedCalderon.CriticalRegularity
