module

public import HilbertGradientRange
public import PhysicalTraceKernel

/-! The actual uniformly coercive linear H1 Dirichlet problem on the
physical fractional boundary graph. The unique solution, bounded symmetric
variational DN map, and independence of both chosen extensions follow from
actual H1 Poincare, closed gradient range, and orthogonal projection. The
coercivity premise here is discharged for the manuscript tensor in
UniformTensorBounds; no PDE solution or trace identity is assumed.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ}

variable (D : SmoothBoundedDomain (m + 1))
  (T : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) →L[ℝ]
    Lp (Space (m + 1)) 2 (domainMeasure D.carrier))
  (K : ℝ) (hK : 0 < K) (hT : ∀ b, ‖b‖ ≤ K * ‖T b‖)

def coercivePhysicalLinearDN : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  HilbertBoundary.projectedBoundaryForm (hilbertWeightedGradientRange D T K hK hT)
    (T.comp (wkpGradientCLM.comp (physicalHilbertLifting D)))

theorem coercivePhysicalLinearDN_symmetric (F H : BoundaryData D 2) :
    coercivePhysicalLinearDN D T K hK hT F H = coercivePhysicalLinearDN D T K hK hT H F :=
  HilbertBoundary.boundaryForm_symmetric _ F H

include K hK hT in
theorem exists_unique_coercivePhysicalLinear_solution (F : BoundaryData D 2) :
    ∃! U : H¹((D.carrier : Set (Space (m + 1)))),
      physicalTraceTwo D U = physicalBoundaryValueTwo D F ∧
      ∀ W : H¹₀((D.carrier : Set (Space (m + 1)))),
        ⟪T (wkpGradientCLM U), hilbertWeightedZeroGradient D T W⟫_ℝ = 0 := by
  let L := physicalHilbertLifting D F
  let G := hilbertWeightedZeroGradient D T
  obtain ⟨U0, hU0, _⟩ := exists_unique_hilbertWeighted_affine_minimizer D T K hK hT
    (T (wkpGradientCLM L))
  let U := L + U0.val
  have htrace : physicalTraceTwo D U = physicalBoundaryValueTwo D F := by
    change physicalTraceTwo D (L + U0.val) = _
    rw [map_add, (physicalTraceTwo_eq_zero_iff D U0.val).mpr U0.property, add_zero]
    exact physicalTraceTwo_lifting D F
  have horth (W : H¹₀((D.carrier : Set (Space (m + 1))))) :
      ⟪T (wkpGradientCLM U), G W⟫_ℝ = 0 := by
    change ⟪T (wkpGradientCLM (L + U0.val)), G W⟫_ℝ = 0
    have hw := hU0.2 W
    change ⟪T (wkpGradientCLM L) + T (wkpGradientCLM U0.val), G W⟫_ℝ = 0 at hw
    simpa only [map_add] using hw
  refine ⟨U, ⟨htrace, horth⟩, ?_⟩
  intro V hV
  have hWV : V - U ∈ h10SubmoduleOn (n := m + 1) (Ω := (D.carrier : Set (Space (m + 1)))) :=
    (physicalTraceTwo_eq_iff_sub_mem_H10 D V U).mp (hV.1.trans htrace.symm)
  let W : H¹₀((D.carrier : Set (Space (m + 1)))) := ⟨V - U, hWV⟩
  have hzero : G W = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪T (wkpGradientCLM (V - U)), G W⟫_ℝ = 0
    rw [map_sub, map_sub, inner_sub_left, hV.2 W, horth W, sub_self]
  have hWzero : W = 0 := (hilbertWeightedZeroGradient_closed_injective D T K hK hT).2
    (hzero.trans (map_zero G).symm)
  have hsub : V - U = 0 := congrArg Subtype.val hWzero
  exact sub_eq_zero.mp hsub

theorem coercivePhysicalLinearDN_extension
    (F H : BoundaryData D 2) (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (hU : physicalTraceTwo D U = physicalBoundaryValueTwo D F)
    (hV : physicalTraceTwo D V = physicalBoundaryValueTwo D H) :
    coercivePhysicalLinearDN D T K hK hT F H =
      ⟪HilbertAffine.residualProjection (hilbertWeightedGradientRange D T K hK hT)
          (T (wkpGradientCLM U)), T (wkpGradientCLM V)⟫_ℝ := by
  let M := hilbertWeightedGradientRange D T K hK hT
  let L := T.comp (wkpGradientCLM.comp (physicalHilbertLifting D))
  have heq (Z : H¹((D.carrier : Set (Space (m + 1))))) (J : BoundaryData D 2)
      (hz : physicalTraceTwo D Z = physicalBoundaryValueTwo D J) :
      HilbertAffine.residualProjection M (L J) =
        HilbertAffine.residualProjection M (T (wkpGradientCLM Z)) := by
    apply HilbertAffine.residualProjection_eq_of_sub_mem
    have hw := (physicalTraceTwo_eq_iff_sub_mem_H10 D (physicalHilbertLifting D J) Z).mp
      ((physicalTraceTwo_lifting D J).trans hz.symm)
    let W : H¹₀((D.carrier : Set (Space (m + 1)))) := ⟨physicalHilbertLifting D J - Z, hw⟩
    have hm : hilbertWeightedZeroGradient D T W ∈ M :=
      LinearMap.mem_range_self (hilbertWeightedZeroGradient D T).toLinearMap W
    change T (wkpGradientCLM (physicalHilbertLifting D J)) - T (wkpGradientCLM Z) ∈ M
    change T (wkpGradientCLM (physicalHilbertLifting D J - Z)) ∈ M at hm
    simpa only [map_sub] using hm
  change ⟪HilbertAffine.residualProjection M (L F), HilbertAffine.residualProjection M (L H)⟫_ℝ = _
  rw [heq U F hU, heq V H hV]
  exact HilbertBoundary.projectedBoundaryForm_conormal M (ContinuousLinearMap.id ℝ _)
    (T (wkpGradientCLM U)) (T (wkpGradientCLM V))

theorem coercivePhysicalLinearDN_solution_formula
    (F H : BoundaryData D 2) (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (hU : physicalTraceTwo D U = physicalBoundaryValueTwo D F)
    (horth : ∀ W : H¹₀((D.carrier : Set (Space (m + 1)))),
      ⟪T (wkpGradientCLM U), hilbertWeightedZeroGradient D T W⟫_ℝ = 0)
    (hV : physicalTraceTwo D V = physicalBoundaryValueTwo D H) :
    coercivePhysicalLinearDN D T K hK hT F H = ⟪T (wkpGradientCLM U), T (wkpGradientCLM V)⟫_ℝ := by
  rw [coercivePhysicalLinearDN_extension D T K hK hT F H U V hU hV]
  have hr : HilbertAffine.residualProjection (hilbertWeightedGradientRange D T K hK hT)
      (T (wkpGradientCLM U)) = T (wkpGradientCLM U) := by
    change (hilbertWeightedGradientRange D T K hK hT).toSubmoduleᗮ.starProjection _ = _
    apply Submodule.starProjection_eq_self_iff.mpr
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    obtain ⟨W, rfl⟩ := hy
    exact horth W
  rw [hr]

end WeightedCalderon.WeakProblem

end
