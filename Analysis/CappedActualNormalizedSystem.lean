module

public import CappedNormalizedNativeIdentity
public import CappedWeightedNativeSystem
public import CappedRelativeLevelAgreement
public import NativeGradientAmplitude

/-!
# Actual amplitude-normalized gradient system from the true capped H1 PDE

A true Moser cap and actual local H2 graph construct an actual vector
L-infinity class Q. Its genuine norm is the local amplitude; the zero
branch is the actual zero gradient a.e. In the positive branch the true
constitutive scale normalizes the actual full weak system, and actual
relative-level clipped matrices have common ellipticity/norm constants.
True scalar loads, signed normalized states and their bounds are all
constructed. All outside constants precede every interior subdomain,
regularization and H1 weak unknown. No amplitude, coefficient, load,
normalized-equation or regularity certificate is a source premise.
This supplies genuine De Giorgi data above the explicit positive relative
level theta. It does not assert the missing zero-level oscillation or
original/boundary gradient continuity.
Author: Codex AI; the actual native rescaling helper
is separately authored by Codex AI and independently reviewed.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_amplitude_normalized_capped_gradient_system {n : ℕ} [Fact (0 < n)]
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
            fun x => Real.exp (b x)*cappedRelativeLevelMatrixEntry p ‖Q‖ ε L θ α0
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          (∀ i j, ‖D i j‖ ≤ Λ) ∧ AEUniformlyElliptic D α ∧
          (∀ k, (F k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*⟪((ε+‖Q‖^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),
              fderiv ℝ (gradient b) x (EuclideanSpace.single k 1)⟫_ℝ) ∧
          (∀ k, ∀ᵐ x ∂domainMeasure n V, ‖F k x‖ ≤ M*‖Q‖) ∧
          (∀ k, IsInteriorWeakDivergenceSolution A (F k) (partialDerivCLM k W)) ∧
          ∀ s : ℝ, |s| ≤ 1 → ∀ k : Fin n,
            IsInteriorWeakDivergenceSolution A ((s/‖Q‖) • F k) ((s/‖Q‖) • partialDerivCLM k W) ∧
            (∀ᵐ x ∂domainMeasure n V, |wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM k W) x| ≤ 1) ∧
            (∀ᵐ x ∂domainMeasure n V, ‖((s/‖Q‖) • F k) x‖ ≤ M) ∧
            ∀ t : ℝ, θ ≤ t → ∀ i j, ∀ᵐ x ∂domainMeasure n V,
              0 < wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM k W-wkpConstant t) x →
                A i j x=D i j x)) := by
  have hn : 0 < n := Fact.out
  obtain ⟨B0,hB0,hBudget⟩ := exists_uniform_capped_gradient_budget_on_compact hn hΩ hΩb hΩne
    p hp b hb hbc E0 hE0 K hK hKΩ
  obtain ⟨M,hM,hLoads⟩ := exists_uniform_relative_capped_Hessian_load p B0 hp b hb hbc
  obtain ⟨α,Λ,α0,hα,hΛ,hα0,hMatrices⟩ := exists_uniform_weighted_relative_capped_level_coefficients
    p θ B0 hp hθ hθ1 b hb hbc
  refine ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,hα0,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  have hV : IsOpen V := hAtlas.isOpen
  have hVc : IsCompact (closure V) := hK.of_isClosed_subset isClosed_closure hVK
  have hVΩ : closure V ⊆ Ω := hVK.trans hKΩ
  have hsub : V ⊆ Ω := subset_closure.trans hVΩ
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨W,_,_,_,_,C,f,hW,_,_,_,_,_,hC,_,_,hf,_,heq⟩ :=
    exists_actual_capped_weighted_bounded_load_system hn hΩ hΩb hΩne hV hVc hVΩ
      p ε L hp hε hε1 hL b hb hbc U hweak E0 hE0 henergy
  have hcap0 := hBudget (fun _ : ℕ => ε) (fun _ : ℕ => L) (fun _ => hε) (fun _ => hε1)
    (fun _ => hL) (fun _ => U) (fun _ => hweak) (fun _ => henergy) 0
  have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.measurableSet hsub U
  have hcapW : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ B0 := by
    filter_upwards [hgrad,hcap0.filter_mono (ae_mono (domainMeasure_le hsub)),
      ae_restrict_mem hV.measurableSet] with x hx hux hmem
    rw [hx]
    exact hux (hVK (subset_closure hmem))
  obtain ⟨Q,hQ,hQB,hQcap,hQzero,_⟩ := exists_actual_native_gradient_amplitude
    (lowerOrderCLM (by omega : 1 ≤ 2) W) B0 hB0.le hcapW
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  by_cases hz : ‖Q‖=0
  · exact Or.inl ⟨hz,hQzero hz⟩
  have hμ : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hz)
  obtain ⟨F,hF,hFbnd⟩ := hLoads (hVc.isBounded.subset subset_closure)
    ‖Q‖ ε L hμ hQB hε hL W hQcap
  let A (i j : Fin n) : DerivLp n ∞ V := ((ε+‖Q‖^2)^((p-2)/2))⁻¹ • C i j
  have hA := native_scaled_capped_coefficients_normalized_jacobian_ae p ‖Q‖ ε L hε hLp
    (fun x => Real.exp (b x))
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) C hC
  have hFscale := native_relative_capped_Hessian_load_eq_scaled p ‖Q‖ ε L b W f F hf hF
  have hEqNorm (k : Fin n) : IsInteriorWeakDivergenceSolution A (F k) (partialDerivCLM k W) := by
    have hh := native_weak_equation_coefficient_smul C (f k) (partialDerivCLM k W) (heq k)
      (((ε+‖Q‖^2)^((p-2)/2))⁻¹)
    rw [← hFscale k] at hh
    exact hh
  obtain ⟨D,hD,hDnorm,hDell⟩ := hMatrices ‖Q‖ ε L hμ hQB hε hL
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).aestronglyMeasurable
  refine Or.inr ⟨hμ,A,D,F,hA,hD,hDnorm,hDell,hF,hFbnd,hEqNorm,?_⟩
  intro s hs k
  have hEqSigned := native_weak_equation_state_smul A (F k) (partialDerivCLM k W) (hEqNorm k) (s/‖Q‖)
  have hvalue := native_signed_partial_normalized_bound W ‖Q‖ s hμ hs hQcap k
  have hload := native_signed_load_normalized_bound (F k) ‖Q‖ s M hμ hs (hFbnd k)
  refine ⟨hEqSigned,hvalue,hload,?_⟩
  intro t ht
  have hbase : wkpBaseCoordinateCLM (partialDerivCLM k W) =
      wkpCoordinateCLM (singleDerivIndex n k) (lowerOrderCLM (by omega : 1 ≤ 2) W) := by
    simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
      derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,DerivIndex.castOrder_singleDerivIndex]
    rfl
  have hcomponent : (wkpBaseCoordinateCLM ((s/‖Q‖) • partialDerivCLM k W) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => (s/‖Q‖)*wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x k := by
    filter_upwards [native_state_smul_base_ae (partialDerivCLM k W) (s/‖Q‖),
      wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1 ≤ 2) W)] with x hx hrow
    rw [hx,hbase]
    exact congrArg (fun z : ℝ => (s/‖Q‖)*z) (hrow k).symm
  exact capped_relative_coefficients_agree_on_signed_normalized_superlevel
    p ‖Q‖ ε L θ α0 t s hμ ht hs (fun x => Real.exp (b x))
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    ((s/‖Q‖) • partialDerivCLM k W) k hcomponent hQcap A D hA hD


end WeightedCalderon.CriticalRegularity
