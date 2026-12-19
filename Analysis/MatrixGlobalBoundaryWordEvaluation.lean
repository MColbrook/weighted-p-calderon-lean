module
public import MatrixGlobalSobolevSourceLift
public import SupercriticalSobolevLift
public import MorreyClosureWordEvaluation

/-! Actual bounded boundary coordinate-word readouts of the genuine zero
Dirichlet matrix source solve on the manuscript domain. Global elliptic
regularity, the actual supercritical Sobolev ladder and Morrey point maps
construct one family of CLMs and ONE norm bound BEFORE every forcing and
every evaluation point. Continuity identifies these maps with genuine
classical derivatives on the ENTIRE closure. No residual-jet estimate,
boundary evaluation or source regularity certificate is assumed.
Codex AI; pinned PDEAtlas elliptic/Sobolev/Morrey
proofs and Mathlib operator norms reused. The earlier interior construction
MatrixSourceMorreyEvaluation by Codex AI is adapted. -/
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

theorem exists_matrixDirichletSource_boundary_word_evaluation {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j, (A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (b : List (Fin (m+1))) :
    ∃ (J : Space (m+1) →
        (WkpSpaceOn (m+1) (b.length+(m+1)+1) 2
          (D.carrier : Set (Space (m+1))) →L[ℝ] ℝ)) (C : ℝ),
      0 < C ∧ (∀ x, ‖J x‖ ≤ C) ∧
      ∀ (F : WkpSpaceOn (m+1) (b.length+(m+1)+1) 2
          (D.carrier : Set (Space (m+1)))) (v : Space (m+1) → ℝ),
        ContDiff ℝ ∞ v →
        v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) →
        ∀ x∈closure (D.carrier : Set (Space (m+1))),
          J x F = PDE.iteratedPartialDeriv b v x := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨atlas,hchart,hinv⟩ :=
    D.smoothBoundary.hasContDiffGraphBoundary.exists_smoothBoundaryAtlas
      D.carrier.isOpen D.bounded
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) :=
    atlas.toC1ExtensionAtlas
  let p : ℝ := ((2*(m+1) : ℕ) : ℝ)
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    apply ENNReal.one_le_ofReal.mpr
    dsimp only [p]
    exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
  have hp : ((m+1 : ℕ) : ℝ) < p := by
    dsimp only [p]
    exact_mod_cast (show m+1 < 2*(m+1) by omega)
  have hp1 : 1 < p := by
    dsimp only [p]
    exact_mod_cast (show 1 < 2*(m+1) by omega)
  have hpq := Real.HolderConjugate.conjExponent hp1
  let q := b.length+(m+1)+1
  obtain ⟨R,hR⟩ := exists_matrixDirichletSource_global_sobolev_lift
    D A hA a ha hArep hElliptic q
  let B : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) :=
    wkpBaseCoordinateCLM.comp R
  have hreg : ∀ F : WkpSpaceOn (m+1) q 2 (D.carrier : Set (Space (m+1))),
      ∃ U : WkpSpaceOn (m+1) (b.length+(m+1)+1) 2
          (D.carrier : Set (Space (m+1))),
        wkpBaseCoordinateCLM U = B F := by
    intro F
    refine ⟨lowerOrderCLM (show q ≤ q+2 by omega) (R F),?_⟩
    rw [wkpBaseCoordinateCLM_lowerOrderCLM]
    rfl
  obtain ⟨L,hL,_⟩ := exists_supercritical_sobolev_source_operator
    D.carrier.isOpen atlas b.length B hreg
  let J (x : Space (m+1)) := morreySourceDerivativeEvaluation
    hp hpq b.reverse (by simp) L x
  let C := ‖morreySourceDerivativeOperator hp hpq b.reverse (by simp) L‖ + 1
  refine ⟨J,C,by dsimp [C]; positivity,?_,?_⟩
  · intro x
    exact (morreySourceDerivativeEvaluation_opNorm_le
      hp hpq b.reverse (by simp) L x).trans (by dsimp [C]; linarith)
  · intro F v hv hrep x hx
    have hbase : baseRepresentative (L F)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) := by
      have hb : (B F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          (wkpBaseCoordinateCLM
            (matrixDirichletSource (by omega) D.bounded A hA
              (wkpBaseCoordinateCLM F)).val : Space (m+1) → ℝ) := by
        change (wkpBaseCoordinateCLM (R F) : Space (m+1) → ℝ) =ᵐ[_] _
        rw [hR]
      exact (hL F).trans hb
    exact morreySourceDerivativeEvaluation_classical_word_closure
      hp hpq b (by simp) L F v hv (hrep.trans hbase.symm) x hx

end WeightedCalderon.DistributionRegularity
