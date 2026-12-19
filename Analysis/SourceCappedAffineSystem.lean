module

public import PhysicalDatumComponentEquation
public import SourceCappedDivergenceSystem

/-!
# Original-data actual physical affine-gradient vector-load system

A true compact logarithmic extension is chosen before all positive caps
and every already chosen original-gamma affine weak state. Actual global
H2 of that SAME state and genuine smooth-datum H2 construct the original-
minus-datum H2 graph. Literal finite L2 vector loads and every all-H10
physical component equation are conclusions. Only Db, the original gradient
and the smooth datum Hessian occur; no derivative of the scalar source or
Hessian of b is used. Author: Codex AI; reuse the
attributed actual source/global H2 and native datum weak-graph proofs.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_source_affine_component_system {n : ℕ} [Fact (0 < n)]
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
        (B : Fin n → Fin n → DerivLp n ∞ (D.carrier : Set (Space n)))
        (F : Fin n → Fin n → DerivLp n 2 (D.carrier : Set (Space n))),
        lowerOrderCLM (by omega : 1 ≤ 2) W=U-G ∧
        (∀ i j,(B i j : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))]
          fun x => jacobianMatrix (cappedRegularizedFlux p 1 ε L) (wkpGradientCLM U x) i j) ∧
        (∀ i j,‖B i j‖≤(cappedUpperConstant p 1 ε L).toNNReal) ∧
        AEUniformlyElliptic B (cappedLowerConstant p 1 ε L) ∧
        (∀ᵐ x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)),∀ i j,B i j x=B j i x) ∧
        (∀ᵐ x ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)),∀ k j,
          F k j x=(if j=k then ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),gradient b x⟫_ℝ else 0)+
            ∑ l : Fin n,B j l x*gradient (PDE.partialDeriv k f0) x l) ∧
        ∀ (k : Fin n) (v : H10SpaceOn n (D.carrier : Set (Space n))),
          interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) v=
            -(∑ j,⟪F k j,derivCoordCLM j v⟫_ℝ) := by
  obtain ⟨b,V,hb,hbc,hV,hclV,hweight,hsource⟩ :=
    exists_actual_source_capped_global_divergence_system D p hp γ hγ f0 hf0
  refine ⟨b,V,hb,hbc,hV,hclV,hweight,?_⟩
  intro ε L hε hL G U hG htrace hweak
  obtain ⟨W0,f,B,hW0,hf,hBrep,hBnorm,hBell,hBsym,hEquation⟩ :=
    hsource ε L hε hL G U hG htrace hweak
  obtain ⟨G2,hG2,hGrad,hHess⟩ := exists_actual_H2_datum_of_smooth_native_value
    D.carrier.isOpen D.bounded f0 hf0 G hG
  let W := W0-G2
  let F := fun k j => physicalComponentDatumLoad B f k (partialDerivCLM k G2) j
  refine ⟨W,B,F,?_,hBrep,hBnorm,hBell,hBsym,?_,?_⟩
  · change lowerOrderCLM (by omega : 1 ≤ 2) (W0-G2)=U-G
    rw [map_sub,hW0,hG2]
  · filter_upwards [hf,ae_all_iff.2 (fun k => physicalComponentDatumLoad_ae B f k (partialDerivCLM k G2)),
      ae_all_iff.2 hHess,ae_all_iff.2 (fun k => wkpGradientCLM_apply_ae (partialDerivCLM k G2))]
      with x hfx hF hhess hrow k j
    change physicalComponentDatumLoad B f k (partialDerivCLM k G2) j x=_
    rw [hF k j,hfx]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    change B j l x*(partialDerivCLM k G2).val (singleDerivIndex n l) x =
      B j l x*gradient (PDE.partialDeriv k f0) x l
    rw [← hrow k l,hhess k]
  · intro k v
    have heq := physicalComponentDatumLoad_vector_equation B f k (partialDerivCLM k W0)
      (partialDerivCLM k G2) (hEquation k) v
    simpa only [W,F,map_sub] using heq

end WeightedCalderon.CriticalRegularity
