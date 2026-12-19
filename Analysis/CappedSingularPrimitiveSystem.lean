module

public import CappedActualNormalizedSystem
public import CappedSingularLower
public import CappedFluxPrimitiveNativeRows

/-!
# Actual singular source PDE with uniform lower ellipticity and flux primitives

The actual capped weighted H1 weak PDE and energy construct the local H2
state, genuine vector amplitude, literal normalized derivative matrix,
actual bounded loads and weak derivative equations. In 1<p<=2 the new
true global normalized lower bound is uniform before epsilon,L and the
state. Genuine H1 flux primitives and their actual infinity/drift classes
are constructed with uniform budgets and exact native L2 row identities.
No H2, amplitude, coefficient, derivative, primitive, load or estimate
certificate is an input. No singular upper tensor bound, negative-part
energy estimate, zero-level alternative or original C1 result is claimed.
Assembly: Codex AI; reused source-system, chain and
native calculus attributions are retained in the imported modules.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_actual_singular_capped_primitive_system {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ B0 α C B1 M : ℝ,0 < B0 ∧ 0 < α ∧ 0 < C ∧ 0 ≤ B1 ∧ 0 ≤ M ∧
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
    exists_actual_amplitude_normalized_capped_gradient_system hΩ hΩb hΩne K hK hKΩ
      p (1/2) hp (by norm_num) (by norm_num) b hb hbc E0 hE0
  obtain ⟨α,hα,hLower⟩ := exists_uniform_normalized_capped_native_lower_of_le_two p hp hp2 b hb hbc
  obtain ⟨C,B1,hC,hB1,hPrimitive⟩ := exists_uniform_actual_capped_native_flux_primitive_rows p B0 hp b hb hbc
  refine ⟨B0,α,C,B1,M,hB0,hα,hC,hB1,hM,?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,?_⟩
  rcases hcase with hzero | ⟨hμ,A,D,F,hA,hD,hDnorm,hDell,hF,hFbound,hEquation,hSigned⟩
  · exact Or.inl hzero
  have hAlower := hLower ‖Q‖ ε L hε (zero_lt_one.trans_le hL)
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) hQcap A hA
  have hVb : Bornology.IsBounded V := hΩb.subset (subset_closure.trans (hVK.trans hKΩ))
  obtain ⟨H,P,β,hP,hPnorm,hβ,hβnorm,hRows⟩ :=
    hPrimitive hAtlas.isOpen hVb ‖Q‖ ε L hμ hQB hε hL W hQcap A hA
  exact Or.inr ⟨hμ,A,F,H,P,β,hAlower,hA,hFbound,hEquation,hP,hPnorm,hβ,hβnorm,hRows⟩


end WeightedCalderon.CriticalRegularity
