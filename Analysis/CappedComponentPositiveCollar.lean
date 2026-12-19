module

public import CappedActualComponentSystem
public import NativeScaleInvariantPositivity
public import CappedFullNativeStructure

/-!
# Actual p>=2 positive collar in maximum-component normalization

The true capped weak PDE and energy construct every state, coefficient,
load and actual amplitude. A small genuine lower-level set yields a
signed partial lower bound and a gradient collar measured against the
actual maximum component. The sqrt(n) load loss is retained explicitly;
the constitutive scale continues to use the Euclidean vector amplitude.
This extends the independently reviewed actual positivity proof to the
amplitude needed for coordinatewise contraction. It retains p>=2,
the true lower-measure branch and original epsilon/L uniformity; no
singular-range or original/boundary C1 conclusion is inferred.
Author: Codex AI; reused actual component-system,
metric-energy, native restriction and affine positivity proofs.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_capped_component_positive_collar_of_two_le {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp2 : 2 ≤ p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ B0 η0 : ℝ, 0 < B0 ∧ 0 < η0 ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
        (hVK : closure V ⊆ K),
      ∀ ε L : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω) = 0) →
      (∫ x, nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∃ (W : WkpSpaceOn n 2 2 V) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hAtlas.isOpen.measurableSet (subset_closure.trans (hVK.trans hKΩ)) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        (∀ᵐ x ∂domainMeasure n V, ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ k : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → R ≤ 1 → ball z R ⊆ V →
          volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x < k1}) ≤ η0*R^n →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),
            k0 ≤ wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x ∧
              k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤ ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖)) := by
  have hp : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,_,hSystem⟩ :=
    exists_actual_maximum_component_normalized_capped_gradient_system hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0
  obtain ⟨ΛFull,hΛFull,hFull⟩ := exists_uniform_full_normalized_capped_native_structure p hp b hb hbc
  obtain ⟨η0,hη0,hPositive⟩ := exists_scale_invariant_native_positivity hq2 hq
    hα hΛFull.le (mul_nonneg hM (Real.sqrt_nonneg (n : ℝ))) hθk (by linarith : -1 ≤ k0) hkk hk1
  refine ⟨B0,η0,hB0,hη0,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,A,D,F,hA,_,_,hDell,_,_,_,hSigned⟩
  · exact Or.inl hz
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hz : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQzero := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hz
    simpa only [hQzero,norm_zero,lt_self_iff_false] using hμ
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hAsym,hApos,hAnorm⟩ := hFull ‖Q‖ ε L hε hLp
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) hQcap A hA
  have hSym : AESymmetricCoefficient A := by intro i j; exact hAsym.mono (fun _ hx => hx i j)
  refine Or.inr ⟨hμ,?_⟩
  intro s hs k z R hR hR1 hz hsmall
  obtain ⟨heq,hvalue,hload,hmatch⟩ := hSigned s hs k
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z R) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z hR)
  let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W
  let f := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hz u
  let a (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hz (A i j)
  let d (i j : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hz (D i j)
  let g : DerivLp n 2 (ball z R) := restrictDerivLp hz f
  have ha (i j : Fin n) : ‖a i j‖ ≤ ΛFull := (norm_restrictDerivLp_le hz _).trans (hAnorm hp2 i j)
  have heqv : IsInteriorWeakDivergenceSolution a g v := heq.restrict isOpen_ball hz
  have hgv : ∀ᵐ x ∂domainMeasure n (ball z R), ‖g x‖ ≤ M*Real.sqrt (n : ℝ) := by
    filter_upwards [restrictDerivLp_apply_ae hz f,
      hload.filter_mono (ae_mono (Measure.restrict_mono hz le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hlower : ∀ᵐ x ∂domainMeasure n V, -1 ≤ wkpBaseCoordinateCLM u x :=
    hvalue.mono (fun _ hx => (abs_le.mp hx).1)
  have hvLower := native_restricted_lower_bound isOpen_ball.measurableSet hz u (-1) hlower
  have hvMatch := native_restricted_coefficient_match hz u θ A D (hmatch θ le_rfl)
  have hvSmall : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) ≤ η0*R^n := by
    have hm := native_restricted_base_predicate_real_measure isOpen_ball.measurableSet hz u (fun t => t < k1) Set.univ
    have hmeq : volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1}) =
        volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
      change (volume (ball z R ∩ {x | wkpBaseCoordinateCLM v x < k1})).toReal = _
      have hr : (domainMeasure n (ball z R)).real {x | wkpBaseCoordinateCLM v x < k1} =
          volume.real (ball z R ∩ {x | wkpBaseCoordinateCLM u x < k1}) := by
        simpa only [Set.univ_inter,Set.inter_univ] using hm
      change ((volume.restrict (ball z R)) _).toReal = _ at hr
      rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hr
      simpa only [inter_comm] using hr
    rw [hmeq]
    exact hsmall
  have hFinal := hPositive z R hR hR1 a d ha (hDell.restrict hz)
    (native_restricted_matrix_symmetric hz A hSym) (native_restricted_matrix_positive hz A hApos)
    g v heqv hgv hvLower hvMatch hvSmall
  have hbase : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z R)]
      wkpBaseCoordinateCLM u := restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  have hsmallR : ball z (R/2) ⊆ ball z R := ball_subset_ball (by linarith)
  have hLowerFinal : ∀ᵐ x ∂volume.restrict (ball z (R/2)), k0 ≤ wkpBaseCoordinateCLM u x := by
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
