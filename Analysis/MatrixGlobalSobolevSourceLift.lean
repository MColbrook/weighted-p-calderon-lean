module
public import SmoothMatrixDirichletClosure
public import QuantitativeSobolevLift
public import PDE.Elliptic.Regularity.Global.HigherOrder

/-! Actual global higher-Sobolev source operators on the manuscript domain.
The real boundary elliptic bootstrap constructs every source graph. The
injective base-coordinate map and Banach closed-graph lifting then construct
ONE bounded linear operator at every requested order. Its norm fixes the
residual constant before ALL forcings; no source regularity or inverse
certificate is supplied. This is the fixed-comparison-matrix ingredient of
the actual Poisson-symbol residual estimate.
Codex AI; attributed pinned PDEAtlas global boundary
regularity and Mathlib closed-graph lifting, adapting the earlier
MatrixSourceSobolevLift interior proof by Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_matrixDirichletSource_global_sobolev_lift {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j,(A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (q : ℕ) :
    ∃ R : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
        WkpSpaceOn (m+1) (q+2) 2 (D.carrier : Set (Space (m+1))),
      ∀ F, wkpBaseCoordinateCLM (R F) =
        wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (wkpBaseCoordinateCLM F)).val := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨atlas,hchart,hinv⟩ :=
    D.smoothBoundary.hasContDiffGraphBoundary.exists_smoothBoundaryAtlas
      D.carrier.isOpen D.bounded
  let C (i j : Fin (m+1)) :
      WkpSpaceOn (m+1) (q+1) ∞ (D.carrier : Set (Space (m+1))) :=
    (global_smooth_contDiffUpToBoundary D.bounded (a i j) (ha i j) (q+1)).toWkpSpaceOn
      D.carrier.isOpen D.bounded ∞
  have hC (i j : Fin (m+1)) :
      (wkpBaseCoordinateCLM (C i j) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j :=
    (global_smooth_contDiffUpToBoundary D.bounded (a i j) (ha i j) (q+1)).toWkpSpaceOn_base_ae
      D.carrier.isOpen D.bounded ∞
  have hCA : (fun i j => wkpBaseCoordinateCLM (C i j)) = A := by
    funext i j
    exact Lp.ext ((hC i j).trans (hArep i j).symm)
  let B : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    wkpBaseCoordinateCLM.comp
      (h10SubtypeL.comp
        ((matrixDirichletSource (by omega) D.bounded A hA).comp wkpBaseCoordinateCLM))
  have hreg : ∀ F : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))),
      ∃ W : WkpSpaceOn (m+1) (q+2) 2 (D.carrier : Set (Space (m+1))),
        wkpBaseCoordinateCLM W = B F := by
    intro F
    let u := matrixDirichletSource (by omega : 0 < m+1) D.bounded A hA
      (wkpBaseCoordinateCLM F)
    have hu : IsWeakDivergenceSolution
        (fun i j => wkpBaseCoordinateCLM (C i j)) (wkpBaseCoordinateCLM F) u := by
      rw [hCA]
      exact (isWeakSolution_iff_isWeakDivergenceSolution D.carrier.isOpen A _ u).mp
        (matrixDirichletSource_weak (by omega) D.bounded A hA _)
    obtain ⟨W,hW⟩ := exists_global_higherOrder_of_isWeakDivergenceSolution
      q atlas (fun i => (hchart i).of_le (by simp))
      (fun i => (hinv i).of_le (by simp)) C
      (fun x i j => a i j x) hC (fun i j => (ha i j).of_le (by simp))
      F u hu α hA.1 hElliptic
    exact ⟨W,Lp.ext hW⟩
  obtain ⟨R,hR⟩ := ContinuousLinearMap.exists_lift_of_injective
    (wkpBaseCoordinateCLM (n := m+1) (m := q+2) (p := 2)
      (Ω := (D.carrier : Set (Space (m+1))))) B
    (wkpBaseCoordinateCLM_injective D.carrier.isOpen) hreg
  exact ⟨R,fun F => DFunLike.congr_fun hR F⟩

end WeightedCalderon.DistributionRegularity
