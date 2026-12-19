module

public import CappedActualNormalizedSystem
public import NativeComponentSuperlevel

/-!
# Actual capped system normalized by its maximum component

All source hypotheses remain the actual weighted capped weak H1 PDE and
relative energy bound. The actual component maximum is constructed from
the actual vector L-infinity class. Genuine signed scalar states have
bound one, loads have the explicit sqrt(n) factor, and their superlevels
match the true clipped matrix at the lower relative level theta/sqrt(n).
The constitutive scale still uses the genuine Euclidean vector amplitude.
No amplitude, coefficient, matching or normalized-equation certificate
is supplied. Constants precede the domain, epsilon, L and weak state.
Author: Codex AI; reuses the actual maximum-component
construction by Codex AI and the prior independently reviewed
actual capped source-system construction.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_maximum_component_normalized_capped_gradient_system {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ B0 α Λ M α0 : ℝ, 0 < B0 ∧ 0 < α ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < α0 ∧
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
        (0 < ‖Q‖ ∧ ∃ (A D : Fin n → Fin n → DerivLp n ∞ V) (F : Fin n → DerivLp n 2 V),
          (∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p ‖Q‖ ε L)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          (∀ i j, (D i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*cappedRelativeLevelMatrixEntry p ‖Q‖ ε L (θ/Real.sqrt (n : ℝ)) α0
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          (∀ i j, ‖D i j‖ ≤ Λ) ∧ AEUniformlyElliptic D α ∧
          (∀ k, (F k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*⟪((ε+‖Q‖^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
              fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) ∧
          (∀ k, ∀ᵐ x ∂domainMeasure n V, ‖F k x‖ ≤ M*‖Q‖) ∧
          (∀ k, IsInteriorWeakDivergenceSolution A (F k) (partialDerivCLM k W)) ∧
          ∀ s : ℝ, |s| ≤ 1 → ∀ k : Fin n,
            IsInteriorWeakDivergenceSolution A ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k) ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) ∧
            (∀ᵐ x ∂domainMeasure n V, |wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x| ≤ 1) ∧
            (∀ᵐ x ∂domainMeasure n V, ‖((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k) x‖ ≤ M*Real.sqrt (n : ℝ)) ∧
            ∀ t : ℝ, θ ≤ t → ∀ i j, ∀ᵐ x ∂domainMeasure n V,
              0 < wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W-wkpConstant t) x →
                A i j x=D i j x)) := by
  have hr : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans_le native_sqrt_card_ge_one
  have hθclip : 0 < θ/Real.sqrt (n : ℝ) := div_pos hθ hr
  have hθclip1 : θ/Real.sqrt (n : ℝ) ≤ 1 :=
    (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hθ1.trans native_sqrt_card_ge_one)
  obtain ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,hα0,hSystem⟩ :=
    exists_actual_amplitude_normalized_capped_gradient_system hΩ hΩb hΩne K hK hKΩ
      p (θ/Real.sqrt (n : ℝ)) hp hθclip hθclip1 b hb hbc E0 hE0
  refine ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,hα0,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hzero | ⟨hμ,A,D,F,hA,hD,hDnorm,hDell,hF,hFbnd,hEqNorm,hSigned⟩
  · exact Or.inl hzero
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hz : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQzero := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hz
    simpa only [hQzero,norm_zero,lt_self_iff_false] using hμ
  refine Or.inr ⟨hμ,A,D,F,hA,hD,hDnorm,hDell,hF,hFbnd,hEqNorm,?_⟩
  intro s hs k
  refine ⟨native_weak_equation_state_smul A (F k) (partialDerivCLM k W) (hEqNorm k)
      (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q),
    native_signed_partial_maximum_component_normalized_bound W Q hQ hMax s hs k,
    native_maximum_component_load_normalized_bound (F k) Q hMax M hM s hs (hFbnd k),?_⟩
  intro t ht i j
  have hOld := (hSigned s hs k).2.2.2 (t/Real.sqrt (n : ℝ))
    (div_le_div_of_nonneg_right ht hr.le) i j
  have hTransfer := native_component_superlevel_to_vector_superlevel W Q hMax s t (hθ.le.trans ht) k
  filter_upwards [hOld,hTransfer] with x hx htransfer hpos
  exact hx (htransfer hpos)


end WeightedCalderon.CriticalRegularity
