module

public import CappedSingularComponentPrimitives
public import NativeScaleInvariantPrimitivePositivity
public import NativePrimitiveRestriction

/-!
# Actual singular capped source has a radius-uniform positive gradient collar

The genuine weighted capped weak PDE and energy construct the actual H2
state, vector infinity class, maximum-component normalized equations,
globally positive lower tensor bound and bounded H1 flux primitives.
The true primitive energy/Sobolev iteration and affine transport give
one actual relative-measure threshold before every radius, epsilon,L
and state. A small literal lower-level set yields a genuine signed
partial lower bound and actual gradient collar against the maximum
component amplitude, retaining sqrt(n) in all source budgets.
No upper derivative-matrix norm, equation, primitive, amplitude, norm,
positivity or regularity certificate is an input. Scope is 1<p<=2;
original C1/Holder and boundary regularity remain separate obligations.
Author: Codex AI; reused actual component-system,
primitive, native weak and affine calculus attributions remain in source.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

theorem exists_actual_capped_component_positive_collar_of_le_two {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hk0 : 0 < k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ B0 η0 : ℝ,0 < B0 ∧ 0 < η0 ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
        (hVK : closure V ⊆ K),
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∃ (W : WkpSpaceOn n 2 2 V) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hAtlas.isOpen.measurableSet (subset_closure.trans (hVK.trans hKΩ)) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ 1 → ball z R ⊆ V →
          volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x < k1}) ≤ η0*R^n →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),
            k0 ≤ wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x ∧
              k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖)) := by
  obtain ⟨B0,α,Cp,B1,M,hB0,hα,hCp,hB1,hM,hSystem⟩ :=
    exists_actual_singular_component_primitive_system hΩ hΩb hΩne K hK hKΩ p hp hp2 b hb hbc E0 hE0
  obtain ⟨η0,hη0,hPositive⟩ := exists_scale_invariant_native_primitive_positivity hq2 hq
    hα hCp.le hM hB1 (by linarith : -1 ≤ k0) hkk hk1
  refine ⟨B0,η0,hB0,hη0,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,A,hA,hArep,hSigned⟩
  · exact Or.inl hz
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hz : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQzero := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hz
    simpa only [hQzero,norm_zero,lt_self_iff_false] using hμ
  refine Or.inr ⟨hμ,?_⟩
  intro s hs k z R hR hR1 hz hsmall
  obtain ⟨hvalue,f,H,β,heq,hload,hβnorm,hHcap,hRows⟩ := hSigned s hs k
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hR)
  let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hz u
  let a (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hz (A i j)
  let g : DerivLp n 2 (ball z R) := restrictDerivLp hz f
  let J (i : Fin n) : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hz (H i)
  let βv : DerivLp n ∞ (ball z R) := restrictDerivLp hz β
  have heqv : IsInteriorWeakDivergenceSolution a g v := heq.restrict isOpen_ball hz
  have hgv : ∀ᵐ x ∂domainMeasure n (ball z R),‖g x‖ ≤ M := by
    filter_upwards [restrictDerivLp_apply_ae hz f,
      hload.filter_mono (ae_mono (Measure.restrict_mono hz le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hlower : ∀ᵐ x ∂domainMeasure n V,-1 ≤ wkpBaseCoordinateCLM u x :=
    hvalue.mono (fun _ hx => (abs_le.mp hx).1)
  have hvLower := native_restricted_lower_bound isOpen_ball.measurableSet hz u (-1) hlower
  have hJcap (i : Fin n) := native_restricted_H1_base_bound isOpen_ball.measurableSet hz (H i) Cp (hHcap i)
  have hβv : ‖βv‖ ≤ B1 := (norm_restrictDerivLp_le hz β).trans hβnorm
  have hRowsv := native_restricted_primitive_row isOpen_ball.measurableSet hz A u H β k hRows
  have hvSmall : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) ≤ η0*R^n := by
    have hm := native_restricted_base_predicate_real_measure isOpen_ball.measurableSet hz u (fun t => t < k1) Set.univ
    have hmeq : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1})=
        volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
      change (volume (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1})).toReal=_
      have hr : (domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM v x < k1}=
          volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
        simpa only [Set.univ_inter,Set.inter_univ] using hm
      change ((volume.restrict (ball z R)) _).toReal=_ at hr
      rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hr
      simpa only [inter_comm] using hr
    rw [hmeq]
    exact hsmall
  have hFinal := hPositive z R hR hR1 a (hA.restrict hz) g v heqv hgv hvLower
    J βv k hβv hRowsv hJcap hvSmall
  have hbase : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z R)]
      wkpBaseCoordinateCLM u := restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  have hsmallR : ball z (R/2) ⊆ ball z R := ball_subset_ball (by linarith)
  have hLowerFinal : ∀ᵐ x ∂volume.restrict (ball z (R/2)),k0 ≤ wkpBaseCoordinateCLM u x := by
    filter_upwards [hFinal,hbase.filter_mono (ae_mono (Measure.restrict_mono hsmallR le_rfl))] with x hx heqx
    exact hx.trans_eq heqx
  have hbaseDerivative : wkpBaseCoordinateCLM (partialDerivCLM k W) =
      wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
    simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
      derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,DerivIndex.castOrder_singleDerivIndex]
    rfl
  have hComponent : (wkpBaseCoordinateCLM u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q)*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k := by
    filter_upwards [native_state_smul_base_ae (partialDerivCLM k W) (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q),
      wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with x hx hrow
    rw [hx,hbaseDerivative]
    exact congrArg (fun z : ℝ => (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q)*z) (hrow k).symm
  filter_upwards [hLowerFinal,hComponent.filter_mono (ae_mono (domainMeasure_le (hsmallR.trans hz)))]
    with x hx hcx
  refine ⟨hx,?_⟩
  have hScaled := mul_le_mul_of_nonneg_right hx hMax.le
  rw [hcx] at hScaled
  calc
    k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤ ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q)*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k)*nativeMaximumComponentAmplitude (domainMeasure n V) Q := hScaled
    _ = s*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k := by field_simp [hMax.ne']
    _ ≤ |s*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k| := le_abs_self _
    _ = |s| * |wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k| := abs_mul _ _
    _ ≤ 1 * |wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ := by
      simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) k

end WeightedCalderon.CriticalRegularity
