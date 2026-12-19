module
public import FullPaperSingularWeightedGradientSourceBridge
public import FullPaperProjectedWeightedCostBridge
public import SingularPhysicalConormalExtension
/-! Literal pure weighted affine cost from the SAME singular residual.
Actual H1 extensions retain the genuine critical-set and finite-energy
admissibility. The cutoff physical trace gives the true extension law;
the complete singular space is identified with the literal pure closed span.
No arbitrary-H01 admissibility or gradient-reading certificate is manufactured.
Codex AI; attributed native singular extension and
Codex AI pure/native closed-space and cost bridges. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actual_singular_physical_minimum_and_conormal
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (c N C δ : ℝ) (hc : 0<c) (hN : 0<N) (hC : 0≤C) (hδ : 0<δ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,c≤γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
    (χ : Space (m+1)→ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hwindow : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ → δ≤‖a x‖)
    (Φ : BoundaryData (toSourceDomain D) 2)
    (U : H¹((D.carrier : Set (Space (m+1)))))
    (hUtrace : physicalTraceTwo (toSourceDomain D) U=
      physicalBoundaryValueTwo (toSourceDomain D)
        (physicalBoundaryCutoff (toSourceDomain D) χ hχ hχc Φ))
    (hU : SingularRecovery.IsAdmissible γ a
      (physicalLpOfL2 (toSourceDomain D) hp2 (wkpGradientCLM U))
      (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume
        (D.carrier : Set (Space (m+1)))))
    (h : Space (m+1)→Space (m+1))
    (hRead : (wkpGradientCLM U : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]h) :
    let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le);
    let Ds := toSourceDomain D;
    let Q := regularPhysicalBoundaryForm Ds hp hp2 C δ hC hδ γ a
      hγm ham hγnonneg hγhi χ hχ hχc;
    ∃ r : Lp (Space (m+1)) 2 (domainMeasure D.carrier),
      IsWeightedAffineMinimizer D.carrier p γ a h r ∧
      Q Φ Φ=‖r‖^2 ∧ Q Φ Φ=weightedBoundaryCost D.carrier p γ a h ∧
      ∀ (Ψ : BoundaryData Ds 2) (V : H¹((D.carrier : Set (Space (m+1)))))
        (k : Space (m+1)→Space (m+1)),
        physicalTraceTwo Ds V=physicalBoundaryValueTwo Ds
          (physicalBoundaryCutoff Ds χ hχ hχc Ψ) →
        SingularRecovery.IsAdmissible γ a
          (physicalLpOfL2 Ds hp2 (wkpGradientCLM V))
          (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume
            (D.carrier : Set (Space (m+1)))) →
        (wkpGradientCLM V : Space (m+1)→Space (m+1))
          =ᵐ[domainMeasure D.carrier]k →
        Integrable (fun x => ⟪r x,linearizedSqrtAction p (γ x) (a x) (k x)⟫_ℝ)
          (domainMeasure D.carrier) ∧
        Q Φ Ψ=∫ x,⟪r x,linearizedSqrtAction p (γ x) (a x) (k x)⟫_ℝ
          ∂domainMeasure D.carrier := by
  let Ds := toSourceDomain D
  let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  let M := SingularCompletion.weightedGradientClosure
    (μ := (volume : Measure (Space (m+1))))
    (Ω := (D.carrier : Set (Space (m+1)))) hp γ a hγm ham hγnonneg
  have hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a :=
    (weightedGradientSpace_eq_singular_source
      D hp hp2 c N hc hN γ a hγm ham hγlo haBound).symm
  let GU := SingularCompletion.quadraticField hp γ a hγm ham hγnonneg
    (physicalLpOfL2 Ds hp2 (wkpGradientCLM U))
    (by
      have hq := hU.2
      dsimp only [Ds,toSourceDomain] at hq ⊢
      rw [map_zero (DirichletGraph.vectorGradient (μ := volume) (Ω := (D.carrier : Set (Space (m+1)))) (p := p)),add_zero] at hq
      exact hq)
  let r := HilbertAffine.residualProjection M GU
  have hGU : (GU : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (γ x) (a x) (h x) := by
    filter_upwards [SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg
      (physicalLpOfL2 Ds hp2 (wkpGradientCLM U))
      (by
      have hq := hU.2
      dsimp only [Ds,toSourceDomain] at hq ⊢
      rw [map_zero (DirichletGraph.vectorGradient (μ := volume) (Ω := (D.carrier : Set (Space (m+1)))) (p := p)),add_zero] at hq
      exact hq),
      coeFn_physicalLpOfL2 Ds hp2 (wkpGradientCLM U),hRead] with x hx hpx hrx
    simpa only [tensorSqrt_apply,linearizedSqrtAction] using!
      (hx.trans (congrArg (fun z : Space (m+1) => tensorSqrt p (γ x) (a x) z)
        (hpx.trans hrx)))
  have hr := projected_weighted_affine_minimizer D.carrier p γ a h M hM GU hGU
  have hSelf := regularPhysicalBoundaryForm_extension_ae
    Ds hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi
    χ hχ hχc hwindow Φ Φ U U hUtrace hUtrace hU hU
  have hQ : regularPhysicalBoundaryForm Ds hp hp2 C δ hC hδ γ a
      hγm ham hγnonneg hγhi χ hχ hχc Φ Φ=‖r‖^2 :=
    hSelf.trans ((HilbertBoundary.projectedBoundaryForm_conormal M
      (ContinuousLinearMap.id ℝ _) GU GU).symm.trans
        (HilbertBoundary.boundaryForm_self ((HilbertAffine.residualProjection M).comp
          (ContinuousLinearMap.id ℝ _)) GU))
  refine ⟨r,hr,hQ,hQ.trans
    (weightedBoundaryCost_eq_of_minimizer D.carrier p γ a h r hr).symm,?_⟩
  intro Ψ V k hVtrace hV hk
  let GV := SingularCompletion.quadraticField hp γ a hγm ham hγnonneg
    (physicalLpOfL2 Ds hp2 (wkpGradientCLM V))
    (by
      have hq := hV.2
      dsimp only [Ds,toSourceDomain] at hq ⊢
      rw [map_zero (DirichletGraph.vectorGradient (μ := volume) (Ω := (D.carrier : Set (Space (m+1)))) (p := p)),add_zero] at hq
      exact hq)
  have hGV : (GV : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (γ x) (a x) (k x) := by
    filter_upwards [SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg
      (physicalLpOfL2 Ds hp2 (wkpGradientCLM V))
      (by
      have hq := hV.2
      dsimp only [Ds,toSourceDomain] at hq ⊢
      rw [map_zero (DirichletGraph.vectorGradient (μ := volume) (Ω := (D.carrier : Set (Space (m+1)))) (p := p)),add_zero] at hq
      exact hq),
      coeFn_physicalLpOfL2 Ds hp2 (wkpGradientCLM V),hk] with x hx hpx hrx
    simpa only [tensorSqrt_apply,linearizedSqrtAction] using!
      (hx.trans (congrArg (fun z : Space (m+1) => tensorSqrt p (γ x) (a x) z)
        (hpx.trans hrx)))
  have he : (fun x => ⟪r x,GV x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪r x,linearizedSqrtAction p (γ x) (a x) (k x)⟫_ℝ :=
    hGV.mono (fun x hx => congrArg (fun z => ⟪r x,z⟫_ℝ) hx)
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) r GV).congr he,?_⟩
  rw [regularPhysicalBoundaryForm_extension_ae
    Ds hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi
    χ hχ hχc hwindow Φ Ψ U V hUtrace hVtrace hU hV,L2.inner_def]
  exact integral_congr_ae he

end PalomarPaper
end
