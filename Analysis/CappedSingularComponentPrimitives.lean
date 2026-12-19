module

public import CappedSingularPrimitiveSystem
public import CappedActualComponentSystem
public import NativePrimitiveScaling

/-!
# Actual singular source primitives in maximum-component normalization

The genuine weighted capped weak PDE and energy construct the H2 state,
actual vector infinity class, literal derivative matrix, actual uniform
lower ellipticity, loads and H1 flux primitives. Genuine max-component
normalization then constructs signed states bounded by one and the true
load and primitive caps with the necessary sqrt(n) loss. Exact native
real linearity supplies the scaled flux row; no normalized equation,
amplitude, primitive, point cap or regularity certificate is an input.
All outside constants precede the regularizations, subdomain and state.
Reuse: separately authored actual max-component construction by Codex AI,
and earlier actual source-system, weak derivative and primitive proofs.
New singular assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_actual_singular_component_primitive_system {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ B0 α Cp B1 M : ℝ,0 < B0 ∧ 0 < α ∧ 0 < Cp ∧ 0 ≤ B1 ∧ 0 ≤ M ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVK : closure V ⊆ K),∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ T : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T x ∂domainMeasure n Ω)=0) →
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
        (0 < ‖Q‖ ∧ ∃ A : Fin n → Fin n → DerivLp n ∞ V,
          AEUniformlyElliptic A α ∧
          (∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p ‖Q‖ ε L)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
            let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W
            (∀ᵐ x ∂domainMeasure n V,|wkpBaseCoordinateCLM u x| ≤ 1) ∧
            ∃ (f : DerivLp n 2 V) (H : Fin n → WkpSpaceOn n 1 2 V) (β : DerivLp n ∞ V),
              IsInteriorWeakDivergenceSolution A f u ∧
              (∀ᵐ x ∂domainMeasure n V,‖f x‖ ≤ M) ∧ ‖β‖ ≤ B1 ∧
              (∀ i,∀ᵐ x ∂domainMeasure n V,‖wkpBaseCoordinateCLM (H i) x‖ ≤ Cp) ∧
              ∀ i,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) u)=
                wkpCoordinateCLM (singleDerivIndex n k) (H i)-β • wkpBaseCoordinateCLM (H i))) := by
  obtain ⟨B0,α,C,B1,M,hB0,hα,hC,hB1,hM,hSystem⟩ :=
    exists_actual_singular_capped_primitive_system hΩ hΩb hΩne K hK hKΩ p hp hp2 b hb hbc E0 hE0
  have hnS : 0 < Real.sqrt (n : ℝ) := zero_lt_one.trans_le native_sqrt_card_ge_one
  refine ⟨B0,α,C*Real.sqrt (n : ℝ),B1,M*Real.sqrt (n : ℝ),hB0,hα,mul_pos hC hnS,hB1,
    mul_nonneg hM (Real.sqrt_nonneg _),?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  have hQcap : ∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖ := by
    filter_upwards [hQ,native_top_class_ae_norm_bound (domainMeasure n V) Q] with x hx hcx
    exact (congrArg norm hx).symm.trans_le hcx
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,A,F,H,P,β,hA,hArep,hF,hEquation,hP,hPnorm,hβ,hβnorm,hRows⟩
  · exact Or.inl hz
  have hMax : 0 < nativeMaximumComponentAmplitude (domainMeasure n V) Q := by
    by_contra h
    have hz : nativeMaximumComponentAmplitude (domainMeasure n V) Q=0 :=
      le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQzero := (native_maximum_component_amplitude_eq_zero_iff (domainMeasure n V) Q).mp hz
    simpa only [hQzero,norm_zero,lt_self_iff_false] using hμ
  refine Or.inr ⟨hμ,A,hA,hArep,?_⟩
  intro s hs k
  let a := s/nativeMaximumComponentAmplitude (domainMeasure n V) Q
  have hH (i : Fin n) := native_H1_base_bound_of_LpTop_rep (H i) (P i) (hP i) (hPnorm i)
  have hScaledCap : |a| * (C*‖Q‖) ≤ C*Real.sqrt (n : ℝ) := by
    dsimp only [a]
    rw [abs_div,abs_of_pos hMax]
    calc
      _ ≤ (1/nativeMaximumComponentAmplitude (domainMeasure n V) Q)*(C*‖Q‖) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hMax.le) (by positivity)
      _ ≤ (1/nativeMaximumComponentAmplitude (domainMeasure n V) Q)*
          (C*(Real.sqrt (n : ℝ)*nativeMaximumComponentAmplitude (domainMeasure n V) Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (native_vector_norm_le_sqrt_card_maximum_component (domainMeasure n V) Q) hC.le) (by positivity)
      _ = _ := by field_simp [hMax.ne']
  refine ⟨native_signed_partial_maximum_component_normalized_bound W Q hQ hMax s hs k,
    a • F k,(fun i => a • H i),β k,
    native_weak_equation_state_smul A (F k) (partialDerivCLM k W) (hEquation k) a,
    native_maximum_component_load_normalized_bound (F k) Q hMax M hM s hs (hF k),
    hβnorm k,?_,native_primitive_row_state_smul A (partialDerivCLM k W) H (β k) k
      (fun i => hRows i k) a⟩
  intro i
  exact (native_H1_scaled_base_bound (H i) a (C*‖Q‖) (hH i)).mono
    (fun _ hx => hx.trans hScaledCap)


end WeightedCalderon.CriticalRegularity
