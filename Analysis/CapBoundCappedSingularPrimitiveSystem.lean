module

public import CapBoundCappedNormalizedSystem
public import CappedSingularLower
public import CappedFluxPrimitiveNativeRows

/-! Cap-bounded actual interior source adapter. New Codex AI adaptation
with attribution to the complete accepted CappedSingularPrimitiveSystem proof by
Codex AI and its cited Mathlib/PDEAtlas foundations.
The true global gradient cap N is explicit; all constructed constants precede
ALL relatively compact interior subdomains, with no fixed interior compact K.
The actual weak PDE and energy are retained. This is auxiliary quantitative
interior data, not an assumed boundary or normalized Holder conclusion. -/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_cap_bounded_singular_capped_primitive_system {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (N : ℝ) (hN : 0≤N) (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ B0 α C B1 M : ℝ,0 < B0 ∧ 0 < α ∧ 0 < C ∧ 0 ≤ B1 ∧ 0 ≤ M ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ T : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U T x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM U x‖≤N) →
      ∃ (W : WkpSpaceOn n 2 2 V) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hAtlas.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ ∃ (A : Fin n → Fin n → DerivLp n ∞ V)
          (F : Fin n → DerivLp n 2 V) (H : Fin n → WkpSpaceOn n 1 2 V) (P β : Fin n → DerivLp n ∞ V),
          AEUniformlyElliptic A α ∧
          (∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p ‖Q‖ ε L)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
          (∀ k,∀ᵐ x ∂domainMeasure n V,‖F k x‖ ≤ M*‖Q‖) ∧
          (∀ k,IsInteriorWeakDivergenceSolution A (F k) (partialDerivCLM k W)) ∧
          (∀ i,(P i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] wkpBaseCoordinateCLM (H i)) ∧
          (∀ i,‖P i‖ ≤ C*‖Q‖) ∧
          (∀ k,(β k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V] PDE.partialDeriv k b) ∧
          (∀ k,‖β k‖ ≤ B1) ∧
          ∀ i k,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))=
            wkpCoordinateCLM (singleDerivIndex n k) (H i)-β k • wkpBaseCoordinateCLM (H i))) := by
  obtain ⟨B0,αclip,Λ,M,α0,hB0,hαclip,hΛ,hM,hα0,hSystem⟩ :=
    exists_cap_bounded_amplitude_normalized_capped_gradient_system hΩ hΩb hΩne
      p (1/2) hp (by norm_num) (by norm_num) b hb hbc N hN E0 hE0
  obtain ⟨α,hα,hLower⟩ := exists_uniform_normalized_capped_native_lower_of_le_two p hp hp2 b hb hbc
  obtain ⟨C,B1,hC,hB1,hPrimitive⟩ := exists_uniform_actual_capped_native_flux_primitive_rows p B0 hp b hb hbc
  refine ⟨B0,α,C,B1,M,hB0,hα,hC,hB1,hM,?_⟩
  intro V hAtlas hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVc hVΩ ε L hε hε1 hL U hweak henergy hcapN
  refine ⟨W,Q,hW,hQ,hQB,?_⟩
  rcases hcase with hzero | ⟨hμ,A,D,F,hA,hD,hDnorm,hDell,hF,hFbound,hEquation,hSigned⟩
  · exact Or.inl hzero
  have hAlower := hLower ‖Q‖ ε L hε (zero_lt_one.trans_le hL)
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) hQcap A hA
  have hVb : Bornology.IsBounded V := hΩb.subset (subset_closure.trans hVΩ)
  obtain ⟨H,P,β,hP,hPnorm,hβ,hβnorm,hRows⟩ :=
    hPrimitive hAtlas.isOpen hVb ‖Q‖ ε L hμ hQB hε hL W hQcap A hA
  exact Or.inr ⟨hμ,A,F,H,P,β,hAlower,hA,hFbound,hEquation,hP,hPnorm,hβ,hβnorm,hRows⟩


end WeightedCalderon.CriticalRegularity
