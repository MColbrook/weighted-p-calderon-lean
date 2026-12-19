module
public import MatrixGlobalSobolevSourceLift
public import SupercriticalSobolevLift

/-! A genuine bounded supercritical source lift on the ENTIRE manuscript
domain, from the actual global elliptic bootstrap and closed-graph Sobolev
ladder. This exposes the actual finite-order operator used by the joint
parameter/spatial Morrey theorem. It adapts the already checked
MatrixGlobalBoundaryWordEvaluation construction; no source regularity or
bounded inverse certificate is supplied.
Codex AI, with attributed pinned PDEAtlas and
Mathlib Sobolev/closed-graph proofs and the earlier interior lift by
Codex AI reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SobolevLift
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩

theorem exists_matrixDirichletSource_supercritical_lift
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (k : ℕ) :
    ∃ L : WkpSpaceOn (m+1) (k+(m+1)+1) 2
        (D.carrier : Set (Space (m+1))) →L[ℝ]
      WkpSpaceOn (m+1) (k+1) (ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ)))
        (D.carrier : Set (Space (m+1))),
      ∀ F, baseRepresentative (L F)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) := by
  obtain ⟨atlas,hchart,hinv⟩ :=
    D.smoothBoundary.hasContDiffGraphBoundary.exists_smoothBoundaryAtlas
      D.carrier.isOpen D.bounded
  let q := k+(m+1)+1
  obtain ⟨R,hR⟩ := exists_matrixDirichletSource_global_sobolev_lift
    D A hA a ha hArep hElliptic q
  let B : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    wkpBaseCoordinateCLM.comp R
  have hreg : ∀ F : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))),
      ∃ U : WkpSpaceOn (m+1) (k+(m+1)+1) 2
          (D.carrier : Set (Space (m+1))),
        wkpBaseCoordinateCLM U = B F := by
    intro F
    refine ⟨lowerOrderCLM (show q ≤ q+2 by omega) (R F),?_⟩
    rw [wkpBaseCoordinateCLM_lowerOrderCLM]
    rfl
  obtain ⟨L,hL,_⟩ := exists_supercritical_sobolev_source_operator
    D.carrier.isOpen atlas k B hreg
  refine ⟨L,?_⟩
  intro F
  have hb : (B F : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) := by
    change (wkpBaseCoordinateCLM (R F) : Space (m+1) → ℝ) =ᵐ[_] _
    rw [hR]
  exact (hL F).trans hb

end WeightedCalderon.DistributionRegularity
