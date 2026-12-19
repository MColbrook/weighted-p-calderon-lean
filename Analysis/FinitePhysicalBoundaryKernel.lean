module
public import BoundaryCutoffFiniteTrace
public import SupportedSmoothExtension

/-! Genuine finite gluing of smooth ambient physical boundary kernels.
The actual physical H1/2 cutoff partition is proved, and the two bounded
linear slots are summed. Every surface integrability and exchange of
finite sums with true integrals follows from the actual local equations.
The resulting ONE compact ambient infinity kernel vanishes outside the
original cutoff product. Local kernel identities are a reusable generic
interface; raw source applications discharge them with canonical DN
operators. No global smoothing or gluing conclusion is assumed.
New Codex AI assembly, retaining actual physical
trace/multiplier and Mathlib finite sum/integration attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 theorem actual_finite_physical_boundary_kernel_gluing
    (D : SmoothBoundedDomain (m+1)) (N : ℕ)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (χ : Fin N → 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hsum : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,
      ∑ i,(χ i).toFun x=1)
    (Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (H : Fin N → Fin N → Space (m+1) × Space (m+1) → ℝ)
    (hH : ∀ i j,ContDiff ℝ ∞ (H i j))
    (hHzero : ∀ i j,∀ z∉(tsupport (TestFunction.mul η (χ i)).toFun ×ˢ
      tsupport (TestFunction.mul η (χ j)).toFun),H i j z=0)
    (hrep : ∀ i j,∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
      (∀ x∈frontier (D.carrier : Set (Space (m+1))),Integrable (fun y => b.toFun y*H i j (x,y)) ν) ∧
      Integrable (fun x => a.toFun x*(∫ y,b.toFun y*H i j (x,y) ∂ν)) ν ∧
      Q (physicalBoundaryCutoff D (TestFunction.mul η (χ i)).toFun
          (TestFunction.mul η (χ i)).contDiff (TestFunction.mul η (χ i)).hasCompactSupport
          (physicalFractionalTraceTwo D (compactBoundaryLift D a)))
        (physicalBoundaryCutoff D (TestFunction.mul η (χ j)).toFun
          (TestFunction.mul η (χ j)).contDiff (TestFunction.mul η (χ j)).hasCompactSupport
          (physicalFractionalTraceTwo D (compactBoundaryLift D b)))=
        ∫ x,a.toFun x*(∫ y,b.toFun y*H i j (x,y) ∂ν) ∂ν) :
    ∃ K : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      (∀ z∉(tsupport η.toFun ×ˢ tsupport η.toFun),K z=0) ∧
      ∀ a b : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
        let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
        (∀ x∈frontier (D.carrier : Set (Space (m+1))),Integrable (fun y => b.toFun y*K (x,y)) ν) ∧
        Integrable (fun x => a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν)) ν ∧
        Q (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D a)))
          (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D b)))=
          ∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν := by
  classical
  let K : Space (m+1) × Space (m+1) → ℝ := fun z => ∑ i,∑ j,H i j z
  have hK : ContDiff ℝ ∞ K := by
    apply ContDiff.sum
    intro i hi
    exact ContDiff.sum (fun j hj => hH i j)
  have hzero : ∀ z∉(tsupport η.toFun ×ˢ tsupport η.toFun),K z=0 := by
    intro z hz
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    exact hHzero i j z (fun h => hz ⟨tsupport_mul_subset_left h.1,tsupport_mul_subset_left h.2⟩)
  have hcompact := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    univ (tsupport η.toFun ×ˢ tsupport η.toFun) isOpen_univ
    (η.hasCompactSupport.prod η.hasCompactSupport) (subset_univ _) K hK.contDiffOn hzero
  refine ⟨K,hK,hcompact.2,hzero,?_⟩
  intro a b
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  have hi (i j : Fin N) := hrep i j a b
  have hinner (x : Space (m+1)) (hx : x∈frontier (D.carrier : Set (Space (m+1)))) :
      Integrable (fun y => b.toFun y*K (x,y)) ν ∧
      (∫ y,b.toFun y*K (x,y) ∂ν)=∑ i,∑ j,∫ y,b.toFun y*H i j (x,y) ∂ν := by
    have hint := integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => (hi i j).1 x hx))
    refine ⟨?_,?_⟩
    · simpa only [K,Finset.mul_sum] using hint
    · change (∫ y,b.toFun y*(∑ i,∑ j,H i j (x,y)) ∂ν)=_
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi i j).1 x hx))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => (hi i j).1 x hx))
  have hfront : ∀ᵐ x ∂ν,x∈frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have houterEq : (fun x => a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν)) =ᵐ[ν]
      fun x => ∑ i,∑ j,a.toFun x*(∫ y,b.toFun y*H i j (x,y) ∂ν) := by
    filter_upwards [hfront] with x hx
    rw [(hinner x hx).2]
    simp only [Finset.mul_sum]
  have hsumInt := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hi i j).2.1))
  have houter : Integrable (fun x => a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν)) ν :=
    hsumInt.congr houterEq.symm
  have hintEq : (∫ x,a.toFun x*(∫ y,b.toFun y*K (x,y) ∂ν) ∂ν)=
      ∑ i,∑ j,∫ x,a.toFun x*(∫ y,b.toFun y*H i j (x,y) ∂ν) ∂ν := by
    rw [integral_congr_ae houterEq,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi i j).2.1))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => (hi i j).2.1))
  have hcut (F : BoundaryData D 2) :
      physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F=
        ∑ i,physicalBoundaryCutoff D (TestFunction.mul η (χ i)).toFun
          (TestFunction.mul η (χ i)).contDiff (TestFunction.mul η (χ i)).hasCompactSupport F := by
    simpa only [_root_.sum_apply] using congrArg
      (fun L : BoundaryData D 2 →L[ℝ] BoundaryData D 2 => L F)
      (physicalBoundaryCutoff_finite_partition D N η χ hsum)
  refine ⟨fun x hx => (hinner x hx).1,houter,?_⟩
  rw [hcut,hcut]
  simp only [map_sum,_root_.sum_apply]
  rw [Finset.sum_comm]
  rw [hintEq]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => (hi i j).2.2))

end WeightedCalderon.GreenSource
