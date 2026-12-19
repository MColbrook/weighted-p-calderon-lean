module
public import HilbertZeroWeightedClosure
public import SourceTestTensorPairing
public import PDEAtlasTraceBridge

/-! The genuine bounded H10-to-weighted-completion map for p>2 and a
bounded fixed background. Membership follows from actual smooth H10
approximation, and its literal DJ integral pairing is proved in L2.
This identifies true collar cutoff states without a scalar readout or
source-solution certificate. The displayed background cap is an actual
AE bound, supplied by the source-data selector in later applications.
Reuse: attributed HilbertZeroWeightedClosure, tensor-square-root and
native weak-gradient proofs. New bridge: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p)
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha

 def boundedH10WeightedEmbedding : H¹₀((D.carrier : Set (Space (m+1)))) →L[ℝ] (M).toSubmodule :=
  (((superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm
    ha.aestronglyMeasurable hγnonneg hγC haBound).comp wkpGradientCLM).comp
    (h10SubtypeL (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))))).codRestrict
    (M).toSubmodule (fun U => superquadratic_H10_weightedGradient_mem_closure
      D hp C N hC hN γ a hγm hγnonneg hγC ha haBound U)

 theorem boundedH10WeightedEmbedding_ae
    (U : H¹₀((D.carrier : Set (Space (m+1))))) :
    ((boundedH10WeightedEmbedding D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U).val :
      Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM U.val x) :=
  coeFn_superquadraticTensorSqrtLpTwo D hp.le C N hC hN γ a hγm
    ha.aestronglyMeasurable hγnonneg hγC haBound (wkpGradientCLM U.val)

 theorem boundedH10WeightedEmbedding_pairing
    (U V : H¹₀((D.carrier : Set (Space (m+1))))) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
      wkpGradientCLM V.val x⟫_ℝ) (domainMeasure D.carrier) ∧
      ⟪boundedH10WeightedEmbedding D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U,
        boundedH10WeightedEmbedding D C N hp hC hN γ a hγm hγnonneg hγC ha haBound V⟫_ℝ =
        ∫ x,⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
          wkpGradientCLM V.val x⟫_ℝ ∂domainMeasure D.carrier := by
  let j := boundedH10WeightedEmbedding D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
  have heq : (fun x => ⟪(j U).val x,(j V).val x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
        wkpGradientCLM V.val x⟫_ℝ := by
    filter_upwards [boundedH10WeightedEmbedding_ae D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U,
      boundedH10WeightedEmbedding_ae D C N hp hC hN γ a hγm hγnonneg hγC ha haBound V,hγnonneg]
      with x hU hV hγx
    rw [hU,hV,tensorSqrt_inner p (γ x) (by linarith) hγx,
      fluxDerivative_symmetric,real_inner_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (j U).val (j V).val).congr heq,?_⟩
  change ⟪(j U).val,(j V).val⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae heq

 theorem boundedH10WeightedEmbedding_test (φ : SmoothTest D.carrier) :
    boundedH10WeightedEmbedding D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
      (testFunctionToH10 (atlasTestOfSmooth φ)) =
      testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ := by
  have hgrad : (wkpGradientCLM (testFunctionToH1 (atlasTestOfSmooth φ)) :
      Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        gradient (φ : Space (m+1) → ℝ) := by
    have hrows : ∀ᵐ x ∂domainMeasure D.carrier,∀ i : Fin (m+1),
        ((testFunctionToH1 (atlasTestOfSmooth φ) : WkpAmbientOn (m+1) 1 2
          (D.carrier : Set (Space (m+1)))) (singleDerivIndex (m+1) i)) x =
            PDE.partialDeriv i (φ : Space (m+1) → ℝ) x := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal))
        (atlasTestOfSmooth φ) (singleDerivIndex (m+1) i)] with x hx
      simpa only [singleDerivIndex_toList,PDE.iteratedPartialDeriv,
        testFunctionToH1,testFunctionToWkp,atlasTestOfSmooth] using hx
    filter_upwards [wkpGradientCLM_apply_ae (testFunctionToH1 (atlasTestOfSmooth φ)),hrows]
      with x hx hr
    ext i
    exact (hx i).trans ((hr i).trans (PDE.gradient_apply_eq_partialDeriv
      (φ : Space (m+1) → ℝ) x i).symm)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [boundedH10WeightedEmbedding_ae D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
      (testFunctionToH10 (atlasTestOfSmooth φ)),
    coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ,hgrad] with x hj he hg
  exact hj.trans ((congrArg (tensorSqrt p (γ x) (a x)) hg).trans he.symm)

end WeightedCalderon.SuperquadraticSource
