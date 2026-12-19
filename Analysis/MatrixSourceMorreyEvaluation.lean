module

public import MatrixSourceSobolevLift
public import SupercriticalSobolevLift
public import MorreyClassicalWordEvaluation

/-! Actual bounded classical coordinate-jet functional of the genuine matrix
source solve, on a TRUE finite Sobolev forcing space. Interior PDE membership,
base injectivity, the actual supercritical Sobolev ladder and genuine Morrey
point maps construct the CLM. ANY true smooth reading is identified pointwise
by actual weak/base identities; no evaluation/lift certificate is supplied.
Codex AI; attributed pinned PDEAtlas
Apache-2.0 elliptic/Sobolev/Morrey and Banach closed-graph constructions reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource WeightedCalderon.SobolevLift
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_matrixSource_classical_word_evaluation
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E)) (hVatlas : letI : Fact (0 < n) := ⟨hn⟩; C2BoundaryAtlas n V)
    (b : List (Fin n)) (x : E) (hx : x ∈ V) :
    ∃ J : WkpSpaceOn n (b.length+n+1) 2 (Ω : Set E) →L[ℝ] ℝ,
      ∀ (F : WkpSpaceOn n (b.length+n+1) 2 (Ω : Set E))
        (v : E → ℝ), ContDiffOn ℝ ∞ v V →
        v =ᵐ[SobolevSpace.domainMeasure n V]
          (wkpBaseCoordinateCLM
            ((matrixDirichletSource hn hΩb A hA (wkpBaseCoordinateCLM F)).val) : E → ℝ) →
        J F = PDE.iteratedPartialDeriv b v x := by
  letI : Fact (0 < n) := ⟨hn⟩
  letI : Boundary.C1ExtensionAtlas n V := hVatlas.toC1ExtensionAtlas
  let p : ℝ := ((2*n : ℕ) : ℝ)
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    apply ENNReal.one_le_ofReal.mpr
    dsimp only [p]
    exact_mod_cast (show 1 ≤ 2*n by omega)⟩
  have hp : (n : ℝ) < p := by
    dsimp only [p]
    exact_mod_cast (show n < 2*n by omega)
  have hp1 : 1 < p := by
    dsimp only [p]
    exact_mod_cast (show 1 < 2*n by omega)
  have hpq := Real.HolderConjugate.conjExponent hp1
  let q := b.length+n+1
  obtain ⟨R,hR⟩ := exists_matrixSource_sobolev_lift
    Ω hn hΩb A hA a ha hArep V hV hVc hVΩ q
  let B : WkpSpaceOn n q 2 (Ω : Set E) →L[ℝ] DerivLp n 2 V :=
    wkpBaseCoordinateCLM.comp R
  have hreg : ∀ F : WkpSpaceOn n q 2 (Ω : Set E),
      ∃ U : WkpSpaceOn n (b.length+n+1) 2 V, wkpBaseCoordinateCLM U = B F := by
    intro F
    refine ⟨lowerOrderCLM (show q ≤ q+2 by omega) (R F),?_⟩
    rw [wkpBaseCoordinateCLM_lowerOrderCLM]
    rfl
  obtain ⟨L,hL,_⟩ := exists_supercritical_sobolev_source_operator hV hVatlas b.length B hreg
  let J := morreySourceDerivativeEvaluation hp hpq b.reverse
    (by simp) L x
  refine ⟨J,?_⟩
  intro F v hv hrep
  have hbase : baseRepresentative (L F) =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM
        ((matrixDirichletSource hn hΩb A hA (wkpBaseCoordinateCLM F)).val) : E → ℝ) := by
    have hb : (B F : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n V]
        (wkpBaseCoordinateCLM
          ((matrixDirichletSource hn hΩb A hA (wkpBaseCoordinateCLM F)).val) : E → ℝ) := by
      change (wkpBaseCoordinateCLM (R F) : E → ℝ) =ᵐ[_] _
      rw [hR]
      exact restrictDerivLp_apply_ae (subset_closure.trans hVΩ) _
    exact (hL F).trans hb
  exact morreySourceDerivativeEvaluation_classical_word hp hpq b (by simp) L F v hv
    (hrep.trans hbase.symm) x hx

end WeightedCalderon.DistributionRegularity
end
