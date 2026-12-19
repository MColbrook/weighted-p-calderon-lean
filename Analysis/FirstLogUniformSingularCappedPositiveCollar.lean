module
public import FirstLogJetCappedNormalizedSystem
public import FirstLogUniformCappedFluxPrimitiveRows
public import NativeScaleInvariantVectorPrimitivePositivity
public import NativePrimitiveRestriction
public import NativePrimitiveScaling
public import CappedSingularLower

/-! Actual singular capped PDE lower-set positivity with ONLY FIRST log jets.
The normalized vector divergence law, actual bounded H1 flux primitives, drift,
true singular lower ellipticity, ball restriction and radius-uniform lower-set
iteration are constructed. Constants precede all logs, domains, amplitudes,
epsilon/caps and actual weak states. Quantitative assumptions on b are only
|b| and ||Db|| on the actual local domain; no uniform Hessian/higher log jet.
The actual local amplitude cap mu<=B remains explicit.
Reuse: attributed first-log system and native primitive/affine calculus;
new source assembly by Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000

theorem exists_first_log_uniform_singular_capped_positive_collar
    {n : ℕ} [Fact (0 < n)]
    (p B J0 J1 : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hk0 : -1 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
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
  obtain ⟨αc,Λ,M,α0,hαc,hΛ,hM,hα0,hSystem⟩ :=
    exists_first_log_jet_uniform_actual_capped_divergence_system
      p (1/2) B J0 J1 hp (by norm_num) (by norm_num) hJ1
  obtain ⟨Cp,hCp,hPrimitive⟩ :=
    exists_first_log_uniform_actual_capped_native_flux_primitive_rows p B J0 J1 hp hJ1
  let α := Real.exp (-J0)*(p-1)
  have hα : 0 < α := mul_pos (Real.exp_pos _) (by linarith)
  obtain ⟨η0,hη0,hPositive⟩ := exists_scale_invariant_native_vector_primitive_positivity
    hq2 hq hα hCp.le hM hJ1 hk0 hkk hk1
  refine ⟨η0,hη0,?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 μ ε L hμ hμB hε hL U hweak hcap
  obtain ⟨W,A,D,F,hW,hA,hD,hDnorm,hDell,hF,hFbound,hEq,hSigned⟩ :=
    hSystem hΩ hΩb hV.isOpen hVc hVΩ b hb hbc hb0 hb1 μ ε L hμ hμB hε hL U hweak hcap
  have hVb : Bornology.IsBounded V := hVc.isBounded.subset subset_closure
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
  have hLower : AEUniformlyElliptic A α := by
    apply normalized_capped_native_global_lower_of_le_two
      p μ ε L (Real.exp (-J0)) hp hp2 hε (zero_lt_one.trans_le hL)
      (Real.exp_pos _) (fun x => Real.exp (b x))
      (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ?_ hcapW A hA
    filter_upwards [ae_restrict_mem hV.isOpen.measurableSet] with x hx
    exact Real.exp_le_exp.mpr (abs_le.mp (hb0 x hx)).1
  obtain ⟨H,P,β,hP,hPnorm,hβ,hβnorm,hRows⟩ :=
    hPrimitive hV.isOpen hVb b hb hbc hb0 hb1 μ ε L hμ hμB hε hL W hcapW A hA
  refine ⟨W,hW,?_⟩
  intro s hs k z R hR hR1 hz hsmall
  obtain ⟨hEqS,hState,hLoad⟩ := hSigned s hs k
  let u := (s/μ) • partialDerivCLM k W
  let Fs := fun i => (s/μ) • F k i
  let Hs := fun i => (s/μ) • H i
  have hHs (i : Fin n) : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpBaseCoordinateCLM (Hs i) x‖ ≤ Cp := by
    have hh := native_H1_scaled_base_bound (H i) (s/μ) (Cp*μ)
      (native_H1_base_bound_of_LpTop_rep (H i) (P i) (hP i) (hPnorm i))
    have hScale : |s/μ| * (Cp*μ) ≤ Cp := by
      rw [abs_div,abs_of_pos hμ]
      calc
        |s|/μ*(Cp*μ)=|s| * Cp := by field_simp [hμ.ne']
        _ ≤ 1*Cp := mul_le_mul_of_nonneg_right hs hCp.le
        _ = Cp := one_mul Cp
    exact hh.mono fun _ hx => hx.trans hScale
  have hRowS := native_primitive_row_state_smul A (partialDerivCLM k W)
    H (β k) k (fun i => hRows i k) (s/μ)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hR)
  let a := fun i j => restrictDerivLp hz (A i j)
  let g := fun i => restrictDerivLp hz (Fs i)
  let v := restrictCLM isOpen_ball.measurableSet hz u
  let J := fun i => restrictCLM isOpen_ball.measurableSet hz (Hs i)
  let βv := restrictDerivLp hz (β k)
  have heqv : ∀ w : H10SpaceOn n (ball z R),
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) v w =
        -(∑ j,⟪g j,derivCoordCLM j w⟫_ℝ) :=
    actual_vector_divergence_equation_restrict hV.isOpen isOpen_ball hz A Fs u hEqS
  have hg : ∀ j,∀ᵐ x ∂domainMeasure n (ball z R),‖g j x‖ ≤ M := by
    intro j
    filter_upwards [restrictDerivLp_apply_ae hz (Fs j),
      (hLoad j).filter_mono (ae_mono (Measure.restrict_mono hz le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hLowerState : ∀ᵐ x ∂domainMeasure n V,-1 ≤ wkpBaseCoordinateCLM u x :=
    hState.mono (fun _ hx => (abs_le.mp hx).1)
  have hv := native_restricted_lower_bound isOpen_ball.measurableSet hz u (-1) hLowerState
  have hJ := fun i => native_restricted_H1_base_bound isOpen_ball.measurableSet hz (Hs i) Cp (hHs i)
  have hβv : ‖βv‖ ≤ J1 := (norm_restrictDerivLp_le hz (β k)).trans (hβnorm k)
  have hRowv := native_restricted_primitive_row isOpen_ball.measurableSet hz A u Hs (β k) k hRowS
  have hvSmall : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) ≤ η0*R^n := by
    have hm := native_restricted_base_predicate_real_measure
      isOpen_ball.measurableSet hz u (fun t => t < k1) Set.univ
    have hr : (domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM v x < k1} =
        volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
      simpa only [Set.univ_inter,Set.inter_univ] using hm
    change ((volume.restrict (ball z R)) _).toReal=_ at hr
    rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hr
    have he : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) =
        volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
      change (volume (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1})).toReal = _
      simpa only [inter_comm] using hr
    exact he.trans_le hsmall
  have hFinal := hPositive z R hR hR1 a (hLower.restrict hz)
    g v heqv hg hv J βv k hβv hRowv hJ hvSmall
  have hbase := restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  filter_upwards [hFinal,hbase.filter_mono
    (ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith : R/2 ≤ R)) le_rfl))]
    with x hx heqx
  exact hx.trans_eq heqx

end WeightedCalderon.CriticalRegularity
