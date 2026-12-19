module

public import CappedGlobalDivergenceSystem

/-!
# Original local positive weight: actual global component divergence system

A true compact logarithmic extension and source smooth atlas are selected
BEFORE all positive caps and every already chosen native weak affine
Dirichlet state.  The actual global H2 graph, symmetric elliptic L-infinity
Jacobian rows and actual scalar L2 logarithmic load are constructed.
The literal weak component load is -<f,D_k test>, where f=J(DU).Db;
thus no Hessian/H1 source bound enters.  No coefficient, H2, classical
solution or linearized equation certificate is a source premise.
Author: Codex AI; reuse the attributed source
extension, genuine global fixed-cap H2 and native weak-flux differentiation.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_source_capped_global_divergence_system {n : ℕ} [Fact (0 < n)]
    (D : SmoothBoundedDomain n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ (b : Space n → ℝ) (V : Set (Space n)),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ IsOpen V ∧
      closure (D.carrier : Set (Space n)) ⊆ V ∧ (∀ x ∈ V,Real.exp (b x)=γ x) ∧
      ∀ ε L : ℝ,0 < ε → 0 < L →
      ∀ G U : WkpSpaceOn n 1 2 (D.carrier : Set (Space n)),
      (wkpBaseCoordinateCLM G : Space n → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] f0 →
      U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space n))) →
      (∀ Z : Wkp0SpaceOn n 1 2 (D.carrier : Set (Space n)),
        Integrable (nativeCappedFluxPair p γ ε L U Z) (SobolevSpace.domainMeasure n (D.carrier : Set (Space n))) ∧
          (∫ x,nativeCappedFluxPair p γ ε L U Z x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)))=0) →
      ∃ (W : WkpSpaceOn n 2 2 (D.carrier : Set (Space n)))
        (f : DerivLp n 2 (D.carrier : Set (Space n)))
        (B : Fin n → Fin n → DerivLp n ∞ (D.carrier : Set (Space n))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
        ((f : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))]
          fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),gradient b x⟫_ℝ) ∧
        (∀ i j,(B i j : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))]
          fun x => jacobianMatrix (cappedRegularizedFlux p 1 ε L) (wkpGradientCLM U x) i j) ∧
        (∀ i j,‖B i j‖≤(cappedUpperConstant p 1 ε L).toNNReal) ∧
        AEUniformlyElliptic B (cappedLowerConstant p 1 ε L) ∧
        (∀ᵐ x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)),∀ i j,B i j x=B j i x) ∧
        ∀ (k : Fin n) (v : H10SpaceOn n (D.carrier : Set (Space n))),
          interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) v=
            -⟪f,derivCoordCLM k v⟫_ℝ := by
  obtain ⟨A,hA,hAi⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  obtain ⟨b,V,hb,hbc,hV,hclV,heq⟩ := Profile.exists_smoothPositiveWeight_compact_log_extension
    D.carrier γ hγ (closure (D.carrier : Set (Space n))) D.bounded.isCompact_closure (subset_refl _)
  refine ⟨b,V,hb,hbc,hV,hclV,heq,?_⟩
  intro ε L hε hL G U hG htrace hweak
  apply exists_weighted_capped_global_divergence_system A (fun a => (hA a).of_le (by simp))
    (fun a => (hAi a).of_le (by simp)) p ε L hp hε hL b hb hbc f0 hf0 G U hG htrace
  have hweight : (fun x => Real.exp (b x))
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] γ := by
    filter_upwards [ae_restrict_mem (μ := volume) D.carrier.isOpen.measurableSet] with x hx
    exact heq x (hclV (subset_closure hx))
  intro Z
  have hpairs : nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z
      =ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))] nativeCappedFluxPair p γ ε L U Z := by
    filter_upwards [hweight] with x hx
    simp only [nativeCappedFluxPair,hx]
  exact ⟨(hweak Z).1.congr hpairs.symm,(integral_congr_ae hpairs).trans (hweak Z).2⟩

end WeightedCalderon.CriticalRegularity
