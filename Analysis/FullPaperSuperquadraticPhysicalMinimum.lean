module
public import FullPaperSuperquadraticWeightedGradientSourceBridge
public import FullPaperProjectedWeightedCostBridge
public import WeightedBoundaryLiftPairing
/-! Every actual H1 extension gives the SAME literal pure weighted affine
minimum and the variational conormal pairing. No smooth-only trace space or
substituted minimizer is used. Codex AI; actual Hilbert
projection and full H1 trace-independence proofs are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actual_superquadratic_physical_minimum_and_conormal
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p) (C N : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hLo : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hHi : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ N)
    (Φ : BoundaryData (toSourceDomain D) 2)
    (U : H¹((D.carrier : Set (Space (m+1)))))
    (hU : physicalTraceTwo (toSourceDomain D) U=
      physicalBoundaryValueTwo (toSourceDomain D) Φ)
    (h : Space (m+1) → Space (m+1))
    (hRead : (wkpGradientCLM U : Space (m+1) → Space (m+1))
      =ᵐ[domainMeasure D.carrier]h) :
    let Ds := toSourceDomain D
    let Q := superquadraticPhysicalBoundaryForm Ds hp C N hC hN γ a hγm hLo hHi ha haBound
    ∃ r : Lp (Space (m+1)) 2 (domainMeasure D.carrier),
      IsWeightedAffineMinimizer D.carrier p γ a h r ∧
      Q Φ Φ=‖r‖^2 ∧ Q Φ Φ=weightedBoundaryCost D.carrier p γ a h ∧
      (∀ (V : H¹((D.carrier : Set (Space (m+1)))))
        (k : Space (m+1) → Space (m+1)),
        physicalTraceTwo Ds V=physicalBoundaryValueTwo Ds Φ →
        (wkpGradientCLM V : Space (m+1) → Space (m+1))
          =ᵐ[domainMeasure D.carrier]k →
        IsWeightedAffineMinimizer D.carrier p γ a k r) ∧
      ∀ (Ψ : BoundaryData Ds 2)
        (V : H¹((D.carrier : Set (Space (m+1)))))
        (k : Space (m+1) → Space (m+1)),
        physicalTraceTwo Ds V=physicalBoundaryValueTwo Ds Ψ →
        (wkpGradientCLM V : Space (m+1) → Space (m+1))
          =ᵐ[domainMeasure D.carrier]k →
        Integrable (fun x => ⟪r x,linearizedSqrtAction p (γ x) (a x) (k x)⟫_ℝ)
          (domainMeasure D.carrier) ∧
        Q Φ Ψ=∫ x,⟪r x,linearizedSqrtAction p (γ x) (a x) (k x)⟫_ℝ
          ∂domainMeasure D.carrier := by
  let Ds := toSourceDomain D
  let M := WeightedCompletion.weightedGradientClosure
    (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
    C hp hC γ a hγm hLo hHi ha
  let T := boundedH1WeightedGradient Ds C N hp hC hN γ a hγm hLo hHi ha haBound
  let r := HilbertAffine.residualProjection M (T U)
  have hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a :=
    (weightedGradientSpace_eq_superquadratic_source D.carrier C hp hC γ a hγm hLo hHi ha).symm
  have hT (V : H¹((D.carrier : Set (Space (m+1)))))
      (k : Space (m+1) → Space (m+1))
      (hk : (wkpGradientCLM V : Space (m+1) → Space (m+1))
        =ᵐ[domainMeasure D.carrier]k) :
      (T V : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (γ x) (a x) (k x) := by
    filter_upwards [boundedH1WeightedGradient_ae Ds C N hp hC hN γ a hγm hLo hHi ha haBound V,
      hk] with x hx hkx
    exact hx.trans (by
      simpa only [tensorSqrt_apply,linearizedSqrtAction] using!
        congrArg (fun z : Space (m+1) => tensorSqrt p (γ x) (a x) z) hkx)
  have hr := projected_weighted_affine_minimizer D.carrier p γ a h M hM (T U) (hT U h hRead)
  have hQ : superquadraticPhysicalBoundaryForm Ds hp C N hC hN γ a hγm hLo hHi ha haBound Φ Φ=
      ‖r‖^2 := by
    rw [superquadraticPhysicalBoundaryForm_extension Ds hp C N hC hN γ a hγm hLo hHi ha haBound
      Φ Φ U U hU hU]
    exact (HilbertBoundary.projectedBoundaryForm_conormal M
      (ContinuousLinearMap.id ℝ _) (T U) (T U)).symm.trans
        (HilbertBoundary.boundaryForm_self ((HilbertAffine.residualProjection M).comp
          (ContinuousLinearMap.id ℝ _)) (T U))
  refine ⟨r,hr,hQ,hQ.trans (weightedBoundaryCost_eq_of_minimizer D.carrier p γ a h r hr).symm,?_,?_⟩
  · intro V k hV hk
    have he : HilbertAffine.residualProjection M (T V)=r :=
      superquadratic_residualGradient_eq_of_trace_eq Ds hp C N hC hN γ a hγm hLo hHi ha haBound
        V U (hV.trans hU.symm)
    have hMin := projected_weighted_affine_minimizer D.carrier p γ a k M hM (T V) (hT V k hk)
    exact (congrArg (IsWeightedAffineMinimizer D.carrier p γ a k) he).mp hMin
  · intro Ψ V k hV hk
    have he : (fun x => ⟪r x,(T V) x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
        fun x => ⟪r x,linearizedSqrtAction p (γ x) (a x) (k x)⟫_ℝ :=
      (hT V k hk).mono (fun x hx => congrArg (fun z => ⟪r x,z⟫_ℝ) hx)
    refine ⟨(L2.integrable_inner (𝕜 := ℝ) r (T V)).congr he,?_⟩
    rw [superquadraticPhysicalBoundaryForm_extension Ds hp C N hC hN γ a hγm hLo hHi ha haBound
      Φ Ψ U V hU hV,L2.inner_def]
    exact integral_congr_ae he

end PalomarPaper
end
