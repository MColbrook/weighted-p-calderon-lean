module

public import PhysicalQuadraticMinimum
public import PhysicalTraceKernel
public import H10LowerGraph

/-!
# Actual singular weighted extension independence from physical trace equality

Finite-energy extension differences are genuine finite-energy zero-trace
Sobolev gradients. Their square-root tensor fields therefore belong to the
literal weighted-gradient subspace. This is derived from actual physical
trace equality through the proved H1-zero-trace and lower-exponent bridges;
weighted membership is not an extra analytic hypothesis.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem singular_quadraticField_sub_mem_closure
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (G H : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))))
    (hG : SingularRecovery.IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))))
    (hH : SingularRecovery.IsAdmissible γ a H (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))))
    (Z : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))
    (hZ : DirichletGraph.vectorGradient Z = G - H) :
    SingularCompletion.quadraticField hp γ a hγm ham hγnonneg G
        (by simpa only [map_zero, add_zero] using hG.2) -
      SingularCompletion.quadraticField hp γ a hγm ham hγnonneg H
        (by simpa only [map_zero, add_zero] using hH.2) ∈
      SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg := by
  have hD := SingularRecovery.isAdmissible_sub hp γ a hγm ham hγnonneg G H 0 0 hG hH
  have hZad : SingularRecovery.IsAdmissible γ a (0 : Lp (Space (m + 1)) (ENNReal.ofReal p)
      (volume.restrict (D.carrier : Set (Space (m + 1))))) Z := by
    unfold SingularRecovery.IsAdmissible
    rw [zero_add, hZ]
    simpa only [SingularRecovery.IsAdmissible, map_zero, sub_self, add_zero] using hD
  let V : SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg := ⟨Z, hZad⟩
  have heq : SingularCompletion.quadraticField hp γ a hγm ham hγnonneg G
        (by simpa only [map_zero, add_zero] using hG.2) -
      SingularCompletion.quadraticField hp γ a hγm ham hγnonneg H
        (by simpa only [map_zero, add_zero] using hH.2) =
      SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg V := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub
        (SingularCompletion.quadraticField hp γ a hγm ham hγnonneg G (by simpa only [map_zero, add_zero] using hG.2))
        (SingularCompletion.quadraticField hp γ a hγm ham hγnonneg H (by simpa only [map_zero, add_zero] using hH.2)),
      SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg G _,
      SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg H _,
      SingularCompletion.coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg V,
      Lp.coeFn_sub G H] with x hs hGx hHx hVx hGHx
    simp only [Pi.sub_apply] at hs hGHx
    have hZx : DirichletGraph.vectorGradient Z x = G x - H x :=
      (congrArg (fun b : Lp (Space (m + 1)) (ENNReal.ofReal p)
        (volume.restrict (D.carrier : Set (Space (m + 1)))) => b x) hZ).trans hGHx
    change SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg V x =
      tensorSqrt p (γ x) (a x) (DirichletGraph.vectorGradient Z x) at hVx
    exact hs.trans ((congrArg₂ (fun z w : Space (m + 1) => z - w) hGx hHx).trans
      ((map_sub (tensorSqrt p (γ x) (a x)) (G x) (H x)).symm.trans
        ((congrArg (fun z => tensorSqrt p (γ x) (a x) z) hZx.symm).trans hVx.symm)))
  rw [heq]
  exact SingularCompletion.weightedGradient_mem_closure hp γ a hγm ham hγnonneg V

theorem singular_quadraticField_residual_eq_of_physical_trace
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (htrace : physicalTraceTwo D U = physicalTraceTwo D V)
    (hU : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM U))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))))
    (hV : SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM V))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))) :
    HilbertAffine.residualProjection (SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg)
      (SingularCompletion.quadraticField hp γ a hγm ham hγnonneg (physicalLpOfL2 D hp2 (wkpGradientCLM U))
        (by simpa only [map_zero, add_zero] using hU.2)) =
      HilbertAffine.residualProjection (SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg)
        (SingularCompletion.quadraticField hp γ a hγm ham hγnonneg (physicalLpOfL2 D hp2 (wkpGradientCLM V))
          (by simpa only [map_zero, add_zero] using hV.2)) := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  let W : H¹₀((D.carrier : Set (Space (m + 1)))) :=
    ⟨U - V, (physicalTraceTwo_eq_iff_sub_mem_H10 D U V).mp htrace⟩
  obtain ⟨Z, _, hgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le W
  let G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))) :=
    physicalLpOfL2 D hp2 (wkpGradientCLM U)
  let H : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))) :=
    physicalLpOfL2 D hp2 (wkpGradientCLM V)
  have hZ : DirichletGraph.vectorGradient Z = G - H := by
    apply Lp.ext
    change (DirichletGraph.vectorGradient Z : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier]
      (wkpGradientCLM (U - V) : Space (m + 1) → Space (m + 1)) at hgrad
    rw [map_sub] at hgrad
    filter_upwards [hgrad, Lp.coeFn_sub (wkpGradientCLM U) (wkpGradientCLM V),
      coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM U), coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM V),
      Lp.coeFn_sub G H] with x hzx hUVx hGx hHx hGHx
    simp only [Pi.sub_apply] at hUVx hGHx
    exact (hzx.trans hUVx).trans (((congrArg₂ (fun z w => z - w) hGx hHx).symm).trans hGHx.symm)
  apply HilbertAffine.residualProjection_eq_of_sub_mem
  exact singular_quadraticField_sub_mem_closure D hp γ a hγm ham hγnonneg G H hU hV Z hZ

end WeightedCalderon.WeakProblem

end
