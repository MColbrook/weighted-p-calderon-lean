module
public import FullPaperSingularPhysicalMinimum
/-! The SAME pure singular minimizer works for EVERY genuinely admissible H1
extension with the same actual physical trace. Full native residual equality
and uniqueness of the literal affine minimum identify that same vector.
No new minimizer or arbitrary-H01 admissibility is selected. Codex AI;
attributed native singular trace independence and full pure-M identification. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem actual_singular_weighted_minimizer_of_same_physical_trace
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (c N : ℝ) (hc : 0<c) (hN : 0<N)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,c≤γ x)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
    (U V : H¹((D.carrier : Set (Space (m+1)))))
    (hTrace : physicalTraceTwo (toSourceDomain D) U=physicalTraceTwo (toSourceDomain D) V)
    (hU : SingularRecovery.IsAdmissible γ a
      (physicalLpOfL2 (toSourceDomain D) hp2 (wkpGradientCLM U))
      (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume
        (D.carrier : Set (Space (m+1)))))
    (hV : SingularRecovery.IsAdmissible γ a
      (physicalLpOfL2 (toSourceDomain D) hp2 (wkpGradientCLM V))
      (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume
        (D.carrier : Set (Space (m+1)))))
    (h k : Space (m+1)→Space (m+1))
    (hRead : (wkpGradientCLM U : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]h)
    (kRead : (wkpGradientCLM V : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier]k)
    (r : Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hr : IsWeightedAffineMinimizer D.carrier p γ a h r) :
    IsWeightedAffineMinimizer D.carrier p γ a k r := by
  let Ds := toSourceDomain D
  let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  let M := SingularCompletion.weightedGradientClosure
    (μ := (volume : Measure (Space (m+1))))
    (Ω := (D.carrier : Set (Space (m+1)))) hp γ a hγm ham hγnonneg
  have hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a :=
    (weightedGradientSpace_eq_singular_source
      D hp hp2 c N hc hN γ a hγm ham hγlo haBound).symm
  let Q (W : H¹((D.carrier : Set (Space (m+1)))))
      (hW : SingularRecovery.IsAdmissible γ a
        (physicalLpOfL2 Ds hp2 (wkpGradientCLM W))
        (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume
          (D.carrier : Set (Space (m+1))))) :=
    SingularCompletion.quadraticField hp γ a hγm ham hγnonneg
      (physicalLpOfL2 Ds hp2 (wkpGradientCLM W))
      (by
        have hq := hW.2
        dsimp only [Ds,toSourceDomain] at hq ⊢
        rw [map_zero (DirichletGraph.vectorGradient (μ := volume)
          (Ω := (D.carrier : Set (Space (m+1)))) (p := p)),add_zero] at hq
        exact hq)
  have hQRead (W : H¹((D.carrier : Set (Space (m+1))))) hW
      (f : Space (m+1)→Space (m+1))
      (hf : (wkpGradientCLM W : Space (m+1)→Space (m+1))
        =ᵐ[domainMeasure D.carrier]f) :
      (Q W hW : Space (m+1)→Space (m+1)) =ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (γ x) (a x) (f x) := by
    filter_upwards [SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg
      (physicalLpOfL2 Ds hp2 (wkpGradientCLM W))
      (by
        have hq := hW.2
        dsimp only [Ds,toSourceDomain] at hq ⊢
        rw [map_zero (DirichletGraph.vectorGradient (μ := volume)
          (Ω := (D.carrier : Set (Space (m+1)))) (p := p)),add_zero] at hq
        exact hq),
      coeFn_physicalLpOfL2 Ds hp2 (wkpGradientCLM W),hf] with x hx hpx hfx
    simpa only [tensorSqrt_apply,linearizedSqrtAction] using!
      (hx.trans (congrArg (fun z : Space (m+1) => tensorSqrt p (γ x) (a x) z)
        (hpx.trans hfx)))
  have hMinU := projected_weighted_affine_minimizer
    D.carrier p γ a h M hM (Q U hU) (hQRead U hU h hRead)
  have hMinV := projected_weighted_affine_minimizer
    D.carrier p γ a k M hM (Q V hV) (hQRead V hV k kRead)
  have hEqU : HilbertAffine.residualProjection M (Q U hU)=r :=
    (hr.2 _ hMinU.1).2.mp
      (le_antisymm (hMinU.2 r hr.1).1 (hr.2 _ hMinU.1).1)
  have hRes : HilbertAffine.residualProjection M (Q U hU)=
      HilbertAffine.residualProjection M (Q V hV) := by
    exact singular_quadraticField_residual_eq_of_physical_trace
      Ds hp hp2 γ a hγm ham hγnonneg U V hTrace hU hV
  exact (congrArg (IsWeightedAffineMinimizer D.carrier p γ a k)
    (hRes.symm.trans hEqU)).mp hMinV

end PalomarPaper
end
