module
public import FirstLogJetCappedNormalizedSystem
public import NativeGradientAmplitude
public import NativeComponentSuperlevel
public import CappedRelativeLevelAgreement
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-! Actual first-log system in TRUE maximum-component normalization.
The genuine local vector infinity class and its maximum component are constructed.
The constitutive sigma uses the Euclidean norm of that SAME class, while states
use its actual maximum component. The sqrt(n) loss in forcing and relative
clipping is explicit. No amplitude, equation, matching or trace certificate is
supplied. Constants precede every coefficient/domain/cap/actual state and depend
only on the true gradient cap B and local FIRST log budgets.
Reuse: actual first-log PDE/H2, native amplitude/component normalization and
superlevel transfer (with their attributions); Codex AI source assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

theorem exists_first_log_capped_maximum_component_system
    {n : ℕ} [Fact (0 < n)] (p θ B J0 J1 : ℝ)
    (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1) :
    ∃ α Λ M α0 : ℝ,0 < α ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < α0 ∧
      ∀ {Ω V : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
      [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ B) →
      ∃ (W : WkpSpaceOn n 2 2 V)
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n V] wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B ∧
        (∀ᵐ x ∂domainMeasure n V,
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q ∧
        ∃ (A D : Fin n → Fin n → DerivLp n ∞ V)
          (F : Fin n → Fin n → DerivLp n 2 V),
          (∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p ‖Q‖ ε L)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          (∀ i j,(D i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*cappedRelativeLevelMatrixEntry p ‖Q‖ ε L
              (θ/Real.sqrt (n : ℝ)) α0
                (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          (∀ i j,‖D i j‖ ≤ Λ) ∧ AEUniformlyElliptic D α ∧
          (∀ k i,(F k i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*gradient b x k*
              ((((ε+‖Q‖^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
                (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) i)) ∧
          (∀ k i,∀ᵐ x ∂domainMeasure n V,‖F k i x‖ ≤ M*‖Q‖) ∧
          (∀ k,∀ v : H10SpaceOn n V,
            interiorVariableCoeffForm (multiplicationCoefficientOperator A)
              (partialDerivCLM k W) v = -(∑ i,⟪F k i,derivCoordCLM i v⟫_ℝ)) ∧
          ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
            (∀ v : H10SpaceOn n V,
              interiorVariableCoeffForm (multiplicationCoefficientOperator A)
                ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
                  partialDerivCLM k W) v =
                -(∑ i,⟪(s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
                  F k i,derivCoordCLM i v⟫_ℝ)) ∧
            (∀ᵐ x ∂domainMeasure n V,
              |wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
                partialDerivCLM k W) x| ≤ 1) ∧
            (∀ i,∀ᵐ x ∂domainMeasure n V,
              ‖((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k i) x‖ ≤
                M*Real.sqrt (n : ℝ)) ∧
            ∀ t : ℝ,θ ≤ t → ∀ i j,∀ᵐ x ∂domainMeasure n V,
              0 < wkpBaseCoordinateCLM
                ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
                  partialDerivCLM k W-wkpConstant t) x → A i j x=D i j x)) := by
  have hr : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans_le native_sqrt_card_ge_one
  have hθc : 0 < θ/Real.sqrt (n : ℝ) := div_pos hθ hr
  have hθc1 : θ/Real.sqrt (n : ℝ) ≤ 1 :=
    (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hθ1.trans native_sqrt_card_ge_one)
  obtain ⟨α,Λ,M,α0,hα,hΛ,hM,hα0,hSystem⟩ :=
    exists_first_log_jet_uniform_actual_capped_divergence_system
      p (θ/Real.sqrt (n : ℝ)) B J0 J1 hp hθc hθc1 hJ1
  refine ⟨α,Λ,M,α0,hα,hΛ,hM,hα0,?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨C,hC,hReg⟩ := exists_weighted_capped_interior_H2_constant
    hΩ hΩb hV.isOpen hVc hVΩ p ε L hp hε hLp
  obtain ⟨_,W,_,hW,_,_⟩ := hReg b hb hbc U hweak
  have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.isOpen.measurableSet (subset_closure.trans hVΩ) U
  have hcapW : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ B := by
    filter_upwards [hgrad,hcap] with x hx hcx
    simpa only [hx] using hcx
  obtain ⟨Q,hQ,hQB,hQcap,hQzero,_⟩ :=
    exists_actual_native_gradient_amplitude (lowerOrderCLM (by omega : 1 ≤ 2) W) B hB hcapW
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  by_cases hz : ‖Q‖=0
  · exact Or.inl ⟨hz,hQzero hz⟩
  have hμ : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hz)
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hm0 : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQ0 := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hm0
    simpa only [hQ0,norm_zero,lt_self_iff_false] using hμ
  have hcapRaw : ∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ ‖Q‖ := by
    filter_upwards [hgrad,hQcap] with x hx hcx
    simpa only [hx] using hcx
  obtain ⟨W2,A,D,F,hW2,hA,hD,hDnorm,hDell,hF,hFbound,hEq,hSigned⟩ :=
    hSystem hΩ hΩb hV.isOpen hVc hVΩ b hb hbc hb0 hb1
      ‖Q‖ ε L hμ hQB hε hL U hweak hcapRaw
  -- Same proof as SourceExteriorWeakIdentity.native_H2_eq_of_lower_eq.
  have hSame : W2=W := by
    apply WkpSpaceOn.ext_of_base_ae hV.isOpen
    have hbSame := congrArg (fun T : WkpSpaceOn n 1 2 V => baseRepresentative T)
      (hW2.trans hW.symm)
    have hbaseSame : baseRepresentative W2=baseRepresentative W := by
      simpa only [baseRepresentative_lowerOrderCLM] using hbSame
    exact EventuallyEq.of_eq hbaseSame
  subst W2
  refine Or.inr ⟨hμ,hMax,A,D,F,hA,hD,hDnorm,hDell,hF,hFbound,hEq,?_⟩
  intro s hs k
  refine ⟨?_,native_signed_partial_maximum_component_normalized_bound W Q hQ hMax s hs k,
    (fun i => native_maximum_component_load_normalized_bound (F k i) Q hMax M hM s hs (hFbound k i)),?_⟩
  · intro v
    rw [map_smul,smul_apply,hEq k v]
    simp only [real_inner_smul_left,smul_eq_mul,←Finset.mul_sum]
    ring
  · intro t ht i j
    have hbase : wkpBaseCoordinateCLM (partialDerivCLM k W) =
        wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
      simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
        derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,
        DerivIndex.castOrder_singleDerivIndex]
      rfl
    have hcomponent : (wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM k W) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] fun x =>
          (s/‖Q‖)*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k := by
      filter_upwards [native_state_smul_base_ae (partialDerivCLM k W) (s/‖Q‖),
        wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with x hx hrow
      rw [hx,hbase]
      exact congrArg (fun a : ℝ => (s/‖Q‖)*a) (hrow k).symm
    have hOld := capped_relative_coefficients_agree_on_signed_normalized_superlevel
      p ‖Q‖ ε L (θ/Real.sqrt (n : ℝ)) α0 (t/Real.sqrt (n : ℝ)) s hμ
      (div_le_div_of_nonneg_right ht hr.le) hs (fun x => Real.exp (b x))
      (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
      ((s/‖Q‖) • partialDerivCLM k W) k hcomponent hQcap A D hA hD i j
    have hTransfer := native_component_superlevel_to_vector_superlevel W Q hMax s t
      (hθ.le.trans ht) k
    filter_upwards [hOld,hTransfer] with x hx htransfer hpos
    exact hx (htransfer hpos)

end WeightedCalderon.CriticalRegularity
