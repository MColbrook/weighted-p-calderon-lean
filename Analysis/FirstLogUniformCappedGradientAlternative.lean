module
public import FirstLogCappedMaximumUpperAlternative
public import FirstLogUniformAllPCappedPositiveCollar
public import NativeVectorComponentLowerMeasureTransfer
public import NativeComponentAmplitudeDrop
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-! Actual ALL-p first-log gradient alternative in true component amplitude.
The same actual capped weak state constructs one H2 W and one genuine vector
infinity class Q. On every small ball there is either an actual Euclidean
gradient floor c||Q||, or a true maximum-component norm contraction on R/2.
The positive branch uses vector normalization. The complementary lower-set
measure is transported to maximum-component normalization with the explicit
sqrt(n) factor; no Euclidean contraction is incorrectly inferred.
All constants precede coefficient/domain/cap/state. Only local first log jets
and the actual uniform gradient cap B are supplied. No recurrence, Holder bound
or desired alternative is assumed. Attributed reuse of actual first-log
upper/lower/native norm proofs; source composition Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

theorem exists_first_log_uniform_capped_gradient_alternative
    {n : ℕ} [Fact (0 < n)] (p B J0 J1 : ℝ)
    (hp : 1 < p) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ R0 τ c : ℝ,0 < R0 ∧ R0 ≤ 1 ∧ 0 < τ ∧ τ < 1 ∧ 0 < c ∧ c ≤ 1 ∧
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
        (0 < ‖Q‖ ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),
          0 < R → R ≤ R0 → ball z (R*2) ⊆ V →
          ((∀ᵐ x ∂volume.restrict (ball z (R/2)),
            c*‖Q‖ ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖) ∨
          (∃ Qr : Lp (EuclideanSpace ℝ (Fin n)) ∞ (volume.restrict (ball z (R/2))),
            (Qr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[volume.restrict (ball z (R/2))] Q ∧
            nativeMaximumComponentAmplitude (volume.restrict (ball z (R/2))) Qr ≤
              τ*nativeMaximumComponentAmplitude (domainMeasure n V) Q)))) := by
  let K := Real.sqrt (n : ℝ)
  have hK1 : 1 ≤ K := native_sqrt_card_ge_one
  have hK : 0 < K := zero_lt_one.trans_le hK1
  let θv := (1/8 : ℝ)/K
  let c := (1/4 : ℝ)/K
  let kv := (1/2 : ℝ)/K
  have hθv : 0 < θv := div_pos (by norm_num) hK
  have hc : 0 < c := div_pos (by norm_num) hK
  have hθv1 : θv ≤ 1 := (div_le_iff₀ hK).mpr (by linarith)
  have hc1 : c ≤ 1 := (div_le_iff₀ hK).mpr (by linarith)
  have hkv1 : kv ≤ 1 := (div_le_iff₀ hK).mpr (by linarith)
  have hθc : θv < c := div_lt_div_of_pos_right (by norm_num) hK
  have hck : c < kv := div_lt_div_of_pos_right (by norm_num) hK
  obtain ⟨η,hη,hPositive⟩ := exists_first_log_uniform_all_p_capped_positive_collar
    (n := n) p θv B J0 J1 hp hθv hθv1 hJ1 hq2 hq hθc (by linarith) hck hkv1
  obtain ⟨R0,τ,hR0,hR01,hHalfτ,hτ1,hUpper⟩ :=
    exists_first_log_capped_maximum_component_upper_alternative
      (n := n) p (1/4) B J0 J1 hp (by norm_num) (by norm_num) hB hJ1
      hq2 hq hη (by norm_num : (1/4 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hτ : 0 < τ := lt_trans (by norm_num : (0 : ℝ) < 1/2) hHalfτ
  refine ⟨R0,τ,c,hR0,hR01,hτ,hτ1,hc,hc1,?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase⟩ :=
    hUpper hΩ hΩb V hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hCase with hZero | ⟨hμ,hDrop⟩
  · exact Or.inl hZero
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hM0 : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQ0 := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hM0
    simpa only [hQ0,norm_zero,lt_self_iff_false] using hμ
  have hGrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.isOpen.measurableSet
      (subset_closure.trans hVΩ) U
  have hRawCap : ∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ ‖Q‖ := by
    filter_upwards [hGrad,hQcap] with x hx hcx
    simpa only [hx] using hcx
  obtain ⟨Z,hZ,hPos⟩ := hPositive hΩ hΩb hVc hVΩ b hb hbc hb0 hb1
    ‖Q‖ ε L hμ hQB hε hL U hweak hRawCap
  have hSame : Z=W := by
    apply WkpSpaceOn.ext_of_base_ae hV.isOpen
    have hh := congrArg (fun T : WkpSpaceOn n 1 2 V => baseRepresentative T) (hZ.trans hW.symm)
    have heq : baseRepresentative Z=baseRepresentative W := by
      simpa only [baseRepresentative_lowerOrderCLM] using hh
    exact EventuallyEq.of_eq heq
  subst Z
  refine Or.inr ⟨hμ,?_⟩
  intro z R hR hRR0 hz
  have hball : ball z R ⊆ V :=
    (ball_subset_ball (by linarith : R ≤ R*2)).trans hz
  have hsmallV : ball z (R/2) ⊆ V :=
    (ball_subset_ball (by linarith : R/2 ≤ R*2)).trans hz
  have hν : volume.restrict (ball z (R/2)) ≤ domainMeasure n V := domainMeasure_le hsmallV
  by_cases hAny : ∃ s : ℝ,|s| ≤ 1 ∧ ∃ i : Fin n,
      volume.real (ball z R ∩ {x |
        wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W) x < kv}) ≤ η*R^n
  · obtain ⟨s,hs,i,hsmall⟩ := hAny
    have hLower := hPos s hs i z R hR (hRR0.trans hR01) hball hsmall
    have hpart : (wkpBaseCoordinateCLM (partialDerivCLM i W) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] fun x => Q x i :=
      (native_partial_base_ae_maximum_component_class W Q hQ i).trans
        (native_maximum_component_classes_ae (domainMeasure n V) Q i)
    apply Or.inl
    filter_upwards [hLower,hpart.filter_mono (ae_mono hν),
      (native_state_smul_base_ae (partialDerivCLM i W) (s/‖Q‖)).filter_mono (ae_mono hν),
      hQ.filter_mono (ae_mono hν)] with x hx hpx hsx hQx
    have hScaled := mul_le_mul_of_nonneg_right hx hμ.le
    rw [hsx,hpx] at hScaled
    have heq : ((s/‖Q‖)*Q x i)*‖Q‖=s*Q x i := by field_simp [hμ.ne']
    rw [heq] at hScaled
    calc
      c*‖Q‖ ≤ s*Q x i := hScaled
      _ ≤ |s*Q x i| := le_abs_self _
      _ = |s| * |Q x i| := abs_mul _ _
      _ ≤ 1*|Q x i| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ ‖Q x‖ := by simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (Q x) i
      _ = _ := congrArg norm hQx
  · have hLowerAll (s : ℝ) (hs : |s| ≤ 1) (i : Fin n) :
        η*R^n ≤ (volume.restrict (ball z R)).real {x |
          wkpBaseCoordinateCLM
            ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x ≤ 1/2} := by
      have hLarge : η*R^n <
          volume.real (ball z R ∩ {x |
            wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W) x < kv}) :=
        lt_of_not_ge (fun hh => hAny ⟨s,hs,i,hh⟩)
      letI : IsFiniteMeasure (volume.restrict (ball z R)) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact measure_ball_lt_top⟩
      have hTransfer := native_vector_component_lower_measure_le_maximum_level
        (domainMeasure_le hball) W Q hMax s (1/2) (by norm_num) i
      have heq : (volume.restrict (ball z R)).real {x |
          wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W) x < kv} =
          volume.real (ball z R ∩ {x |
            wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM i W) x < kv}) := by
        change ((volume.restrict (ball z R)) _).toReal=(volume _).toReal
        rw [Measure.restrict_apply' isOpen_ball.measurableSet]
        simp only [inter_comm]
      exact hLarge.le.trans (heq.symm.trans_le (by simpa only [kv,K] using hTransfer))
    apply Or.inr
    refine ⟨nativeRestrictedVectorClass hν Q,nativeRestrictedVectorClass_ae hν Q,?_⟩
    apply native_maximum_component_drop_of_signed_native_bounds hν W Q hQ hMax hτ.le
    · intro i
      exact hDrop 1 (by norm_num) i z R hR hRR0 hz (hLowerAll 1 (by norm_num) i)
    · intro i
      exact hDrop (-1) (by norm_num) i z R hR hRR0 hz (hLowerAll (-1) (by norm_num) i)

end WeightedCalderon.CriticalRegularity
