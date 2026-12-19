module

public import MatrixSourceSmoothTest
public import QuantitativeSobolevLift

/-! Actual higher-Sobolev CLM for the genuine unshifted matrix Dirichlet solve.
Every Sobolev forcing F has a true H^{q+2} local graph by the REAL interior PDE
regularity theorem. Base injectivity and the genuine Banach closed-graph lift
construct ONE bounded linear operator. No higher-regularity/inverse/lift
certificate is supplied. Codex AI; pinned PDEAtlas
Apache-2.0 interior regularity/closed-graph lift and actual matrix source reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_matrixSource_sobolev_lift
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E)) (q : ℕ) :
    ∃ R : WkpSpaceOn n q 2 (Ω : Set E) →L[ℝ] WkpSpaceOn n (q+2) 2 V,
      ∀ F, wkpBaseCoordinateCLM (R F) =
        restrictDerivLp (subset_closure.trans hVΩ)
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA (wkpBaseCoordinateCLM F)).val)) := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  let B : WkpSpaceOn n q 2 (Ω : Set E) →L[ℝ] DerivLp n 2 V :=
    (restrictDerivLp (subset_closure.trans hVΩ)).comp
      (wkpBaseCoordinateCLM.comp
        (h10SubtypeL.comp
          ((matrixDirichletSource hn hΩb A hA).comp wkpBaseCoordinateCLM)))
  have hreg : ∀ F : WkpSpaceOn n q 2 (Ω : Set E),
      ∃ U : WkpSpaceOn n (q+2) 2 V, wkpBaseCoordinateCLM U = B F := by
    intro F
    let u := (matrixDirichletSource hn hΩb A hA (wkpBaseCoordinateCLM F)).val
    have hfull : IsInteriorWeakFullDivergenceSolution A 0 0
        (wkpBaseCoordinateCLM F) u := by
      apply (native_full_zero_iff_principal (Ω : Set E) A _ u).2
      exact matrixDirichletSource_interiorWeak Ω hn hΩb A hA _
    obtain ⟨W,hW⟩ := exists_interior_higherOrder_of_contDiffOn q Ω.isOpen
      A 0 0 a 0 0
      (fun i j => (ha i j).of_le (by simp))
      (fun i => contDiffOn_const) contDiffOn_const hArep
      (fun i => Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n (Ω : Set E)))
      (Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n (Ω : Set E)))
      hA F u hfull hV hVc hVΩ
    refine ⟨W,?_⟩
    exact hW
  obtain ⟨R,hR⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (n := n) (m := q+2) (p := 2) (Ω := V)) B
    (wkpBaseCoordinateCLM_injective hV) hreg
  refine ⟨R,?_⟩
  intro F
  exact DFunLike.congr_fun hR F

end WeightedCalderon.DistributionRegularity
end
