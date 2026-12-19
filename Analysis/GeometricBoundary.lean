module

public import WeakProblem
public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
public import PDE.Analysis.Calculus.ImplicitFunction.Superlevel

/-!
# Geometric charts from the manuscript's actual smooth domains

The local defining functions in `WeakProblem.HasSmoothBoundary` imply genuine
smooth graph boundary and hence a finite operational extension/trace atlas.
No chart, extension operator, or trace estimate is assumed as a new field.

The coordinate construction and implicit-superlevel proof below are adapted
from PDEAtlas, Apache-2.0, commit
`5667695a5658fd715b2b0066e961f33fe056b258`, file
`PDE/Spaces/Sobolev/Boundary/Atlas/Geometric/RegularLevel.lean`, by the
PDEAtlas Team. The adaptation uses a separate defining function at each
boundary point, as required by the manuscript's domain definition. All reused
proofs and the adaptation are rechecked with this project's pinned Lean 4.35.0.

Author of the adaptation: Codex AI. This module
needs review by a different reviewer; the author is not an independent reviewer.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open Filter Set SobolevSpace.Boundary
open scoped Topology ContDiff
open SobolevSpace.Trace.HalfSpace

private theorem exists_positive_normal_coordinates {n : ℕ}
    (ℓ : Space (n + 1) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ e : Space (n + 1) ≃L[ℝ] (Space n × ℝ), 0 < ℓ (e.symm (0, 1)) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), ℓ (EuclideanSpace.single j 1) ≠ 0 := by
    by_contra! h
    apply hℓ
    have hz : ℓ.toLinearMap = 0 :=
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.ext fun j ↦ by
        simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
          ContinuousLinearMap.coe_coe, LinearMap.zero_apply] using h j
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun hz x
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j (Fin.last n))
  let e := P.toContinuousLinearEquiv.trans tangentialNormalContinuousLinearEquiv
  have haxis : e.symm (0, 1) = EuclideanSpace.single j 1 := by
    have hlast : joinTangentialNormal (0, 1) =
        EuclideanSpace.single (Fin.last n) 1 := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
    change P.symm (joinTangentialNormal (0, 1)) = _
    rw [hlast]
    simp [P]
  by_cases hpos : 0 < ℓ (EuclideanSpace.single j 1)
  · exact ⟨e, haxis ▸ hpos⟩
  · refine ⟨(LinearIsometryEquiv.neg ℝ : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1)
      ).toContinuousLinearEquiv.trans e, ?_⟩
    change 0 < ℓ (-e.symm (0, 1))
    rw [map_neg, haxis]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hj)

/-- Actual smooth local defining functions give smooth local boundary graphs.
The order is smooth C∞, rather than analytic Cω. -/
theorem HasSmoothBoundary.hasContDiffGraphBoundary
    {n : ℕ} [Fact (0 < n)] {Ω : TopologicalSpace.Opens (Space n)}
    (hΩ : HasSmoothBoundary Ω) :
    HasContDiffGraphBoundary (⊤ : ℕ∞) (Ω : Set (Space n)) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 (Fact.out : 0 < 0))
  | succ n =>
    intro x hx
    obtain ⟨U, hxU, ρ, hρ, hρzero, hρregular, hside⟩ := hΩ x hx
    have hdρ : DifferentiableAt ℝ ρ x :=
      ((hρ.contDiffAt (U.isOpen.mem_nhds hxU)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).differentiableAt one_ne_zero
    have hregular : fderiv ℝ (-ρ) x ≠ 0 := by
      rw [fderiv_neg]
      simpa only [neg_ne_zero, ← fderivWithin_of_isOpen U.isOpen hxU] using hρregular
    obtain ⟨e, he⟩ := exists_positive_normal_coordinates
      (fderiv ℝ (-ρ) x) hregular
    let F : Space n × ℝ → ℝ := fun y ↦ (-ρ) (e.symm y)
    let T := e.symm ⁻¹' (U : Set (Space (n + 1)))
    have hT : IsOpen T := U.isOpen.preimage e.symm.continuous
    have hex : e x ∈ T := by
      change e.symm (e x) ∈ (U : Set (Space (n + 1)))
      rw [e.symm_apply_apply]
      exact hxU
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) F T :=
      hρ.neg.comp e.symm.contDiff.contDiffOn (fun _ hy ↦ hy)
    have hpartial : 0 < fderiv ℝ F (e x) (0, 1) := by
      have hdf : HasFDerivAt F
          ((fderiv ℝ (-ρ) x).comp e.symm.toContinuousLinearMap) (e x) := by
        have hd' : HasFDerivAt (-ρ)
            (fderiv ℝ (-ρ) x) (e.symm (e x)) := by
          simpa only [e.symm_apply_apply] using hdρ.neg.hasFDerivAt
        simpa only [Function.comp_def, e.symm_apply_apply] using
          hd'.comp (e x) e.symm.hasFDerivAt
      rw [hdf.fderiv]
      exact he
    obtain ⟨g, s, hs, hxs, hg, hgx, hlocal⟩ :=
      hF.exists_implicit_superlevel_graph hT (by simp) hex hpartial
    refine ⟨e, g, s, hs, hxs, hg, ?_, ?_⟩
    · simpa only [F, e.symm_apply_apply, Pi.neg_apply, hρzero, neg_zero] using hgx.symm
    · filter_upwards [e.continuous.continuousAt hlocal, U.isOpen.mem_nhds hxU] with y hy hyU
      have hsidey : y ∈ (Ω : Set (Space (n + 1))) ↔ ρ y < 0 := by
        have := Set.ext_iff.mp hside y
        simpa only [mem_inter_iff, mem_setOf_eq, hyU, true_and] using this
      change F (e x) < F (e y) ↔ g (e y).1 < (e y).2 at hy
      simpa only [F, e.symm_apply_apply, Pi.neg_apply, hρzero, neg_zero, neg_pos, ← hsidey] using hy

/-- The source smooth domain has genuine C1 graph boundary. -/
theorem SmoothBoundedDomain.hasC1GraphBoundary
    {n : ℕ} [Fact (0 < n)] (D : SmoothBoundedDomain n) :
    HasC1GraphBoundary (D.carrier : Set (Space n)) :=
  D.smoothBoundary.hasContDiffGraphBoundary.hasC1GraphBoundary (by simp)

/-- A finite operational atlas is constructed from the source smooth domain.
This is a conclusion, not an extra assumption on the domain. -/
theorem SmoothBoundedDomain.nonemptyExtensionAtlas
    {n : ℕ} [Fact (0 < n)] (D : SmoothBoundedDomain n) :
    Nonempty (C1ExtensionAtlas n (D.carrier : Set (Space n))) := by
  obtain ⟨atlas, _, _⟩ := D.smoothBoundary.hasContDiffGraphBoundary.exists_c1ExtensionAtlas
    (by simp) D.carrier.isOpen D.bounded
  exact ⟨atlas⟩

end WeightedCalderon.WeakProblem
