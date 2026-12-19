module

public import CappedActualComponentSystem
public import NativeScaleUpperAlternative

/-!
# Actual capped maximum-component upper alternative, every p>1

The actual capped weighted H1 equation and energy construct the genuine
H2 graph, vector infinity class, maximum-component normalized states,
comparison matrices and loads. For any prescribed positive lower-set
measure, one radius threshold and one strict upper factor precede all
interior domains, epsilon/L, states, centres, radii and signed directions.
The true full equation, R² load and R^n measure scaling are all discharged.
This is the actual upper branch of the gradient alternative; it does not
supply the separate positive-collar singular branch or gradient continuity.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_capped_component_upper_alternative {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {m k0 : ℝ} (hm : 0 < m) (hθk : θ < k0) (hk01 : k0 < 1) :
    ∃ B0 R0 τ : ℝ,0 < B0 ∧ 0 < R0 ∧ R0 ≤ 1 ∧ k0 < τ ∧ τ < 1 ∧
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
        (0 < ‖Q‖ ∧ ∀ s : ℝ,|s| ≤ 1 → ∀ i : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ R0 → ball z (R*2) ⊆ V →
          m*R^n ≤ (volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM
            ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x ≤ k0} →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),wkpBaseCoordinateCLM
            ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W) x ≤ τ)) := by
  obtain ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,_,hSystem⟩ :=
    exists_actual_maximum_component_normalized_capped_gradient_system hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0
  obtain ⟨R0,τ,hR0,hR01,hkτ,hτ1,hUpper⟩ := exists_scale_uniform_actual_upper_alternative
    hq2 hq hα hΛ (mul_nonneg hM (Real.sqrt_nonneg (n : ℝ))) hm (hθ.le.trans hθk.le) hk01
  refine ⟨B0,R0,τ,hB0,hR0,hR01,hkτ,hτ1,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,A,D,F,_,_,hDnorm,hDell,_,_,_,hSigned⟩
  · exact Or.inl hz
  refine Or.inr ⟨hμ,?_⟩
  intro s hs i z R hR hRR0 hz hlower
  obtain ⟨heq,hvalue,hload,hmatch⟩ := hSigned s hs i
  have h2R : 0 < R*2 := mul_pos hR (by norm_num)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z (R*2)) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z h2R)
  let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W
  let f := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F i
  let v : WkpSpaceOn n 1 2 (ball z (R*2)) := restrictCLM isOpen_ball.measurableSet hz u
  let a (j k : Fin n) : DerivLp n ∞ (ball z (R*2)) := restrictDerivLp hz (A j k)
  let d (j k : Fin n) : DerivLp n ∞ (ball z (R*2)) := restrictDerivLp hz (D j k)
  let g : DerivLp n 2 (ball z (R*2)) := restrictDerivLp hz f
  have hd (j k : Fin n) : ‖d j k‖ ≤ Λ := (norm_restrictDerivLp_le hz _).trans (hDnorm j k)
  have heqv : IsInteriorWeakDivergenceSolution a g v := heq.restrict isOpen_ball hz
  have hgv : ∀ᵐ x ∂domainMeasure n (ball z (R*2)),‖g x‖ ≤ M*Real.sqrt (n : ℝ) := by
    filter_upwards [restrictDerivLp_apply_ae hz f,
      hload.filter_mono (ae_mono (Measure.restrict_mono hz le_rfl))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hvUpper : ∀ᵐ x ∂domainMeasure n (ball z (R*2)),wkpBaseCoordinateCLM v x ≤ 1 :=
    native_restricted_upper_bound isOpen_ball.measurableSet hz u 1
      (hvalue.mono (fun _ hx => (abs_le.mp hx).2))
  have hvMatch (j k : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z (R*2)),
      k0 < wkpBaseCoordinateCLM v x → a j k x=d j k x := by
    have hm := native_restricted_coefficient_match hz u k0 A D (hmatch k0 hθk.le) j k
    filter_upwards [hm,native_shifted_base_ae v k0] with x hx hshift hpos
    apply hx
    rw [hshift]
    exact sub_pos.mpr hpos
  have hbase : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z (R*2))]
      wkpBaseCoordinateCLM u := restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  have hR2 : ball z R ⊆ ball z (R*2) := ball_subset_ball (by linarith)
  have hvLower : m*R^n ≤ (volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM v x ≤ k0} := by
    have heqLevel : {x | wkpBaseCoordinateCLM v x ≤ k0} =ᵐ[volume.restrict (ball z R)]
        {x | wkpBaseCoordinateCLM u x ≤ k0} :=
      (hbase.filter_mono (ae_mono (Measure.restrict_mono hR2 le_rfl))).preimage {t : ℝ | t ≤ k0}
    exact hlower.trans_eq (measureReal_congr heqLevel).symm
  have hFinal := hUpper z R hR hRR0 a d hd (hDell.restrict hz) g v heqv hgv hvUpper hvLower hvMatch
  have hsmallR : ball z (R/2) ⊆ ball z (R*2) := ball_subset_ball (by linarith)
  filter_upwards [hFinal,hbase.filter_mono (ae_mono (Measure.restrict_mono hsmallR le_rfl))]
    with x hx hrep
  exact hrep.symm.trans_le hx


end WeightedCalderon.CriticalRegularity
