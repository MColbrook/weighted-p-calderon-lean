module
public import BoundedH10WeightedEmbedding
public import SuperquadraticPhysicalBoundary

/-! Actual weighted gradients of arbitrary native H1 boundary lifts and
their literal DJ pairing with genuine compact interior tests. The lift
need not have zero trace or admit a global scalar source realization.
These are the actual tensor-square-root maps used in the physical
boundary form. Fixed-background coefficient and gradient caps remain
explicit, as in the actual source-data selector. No desired variational
source, projection or DN smoothing identity is supplied.
New proof assembly: Codex AI, reusing attributed
actual tensor multiplier, test density and physical trace foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev Topology Gradient
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p)
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)

 def boundedH1WeightedGradient : H¹((D.carrier : Set (Space (m+1)))) →L[ℝ]
    Lp (Space (m+1)) 2 (domainMeasure D.carrier) :=
  (superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm
    ha.aestronglyMeasurable hγnonneg hγC haBound).comp wkpGradientCLM

 theorem boundedH1WeightedGradient_ae
    (U : H¹((D.carrier : Set (Space (m+1))))) :
    (boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U :
      Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM U x) :=
  coeFn_superquadraticTensorSqrtLpTwo D hp.le C N hC hN γ a hγm
    ha.aestronglyMeasurable hγnonneg hγC haBound (wkpGradientCLM U)

 theorem boundedH1WeightedGradient_test_pairing
    (U : H¹((D.carrier : Set (Space (m+1))))) (ψ : SmoothTest D.carrier) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),
      gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ) (domainMeasure D.carrier) ∧
      ⟪boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U,
        (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ).val⟫_ℝ =
        ∫ x,⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),
          gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by
  let E := boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U
  let z := testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ
  have hpair : (fun x => ⟪E x,z.val x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ := by
    filter_upwards [boundedH1WeightedGradient_ae D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U,
      coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ,hγnonneg]
      with x hU hψ hγx
    rw [hU,hψ,tensorSqrt_inner p (γ x) (by linarith) hγx,
      fluxDerivative_symmetric,real_inner_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) E z.val).congr hpair,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hpair

end WeightedCalderon.SuperquadraticSource
