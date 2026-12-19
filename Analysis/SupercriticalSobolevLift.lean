module

public import SobolevL2Restriction
public import PDE.Elliptic.Regularity.Global.SmoothBoundary
public import PDE.Spaces.Sobolev.GraphSpace.Operators.OrderRestriction

/-! A true bounded supercritical Sobolev source operator.
The genuine bounded-domain Sobolev ladder supplies W^{k+1,2n} membership
from H^{k+n+1} membership. The proved L2-base injective Banach lift derives
ONE bounded operator, with its norm constant before all sources; no
uniform regularity estimate is an input. Reuse: PDEAtlas Team Apache-2.0,
5667695a5658fd715b2b0066e961f33fe056b258, Global.SmoothBoundary's actual
exists_supercriticalSobolevJet and the genuine closed-graph lifting proof.
New assembly: Codex AI. Actual higher membership is
explicit here and must be proved in each PDE application. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev

variable {n : ℕ} [Fact (0 < n)]
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

/- The following two equality-elimination helpers reuse verbatim the pinned
PDEAtlas private exponent-transfer proofs, with local names only. -/
private def castExponentGraph
    {k : ℕ} {p q : ℝ≥0∞} {Omega : Set (ℝ^n)}
    (hpq : p = q) (W : W^{k,p}(Omega)) :
    W^{k,q}(Omega) := by
  subst q
  exact W

private theorem baseRepresentative_castExponentGraph
    {k : ℕ} {p q : ℝ≥0∞} {Omega : Set (ℝ^n)}
    (hpq : p = q) (W : W^{k,p}(Omega)) :
    baseRepresentative (castExponentGraph hpq W) =
      baseRepresentative W := by
  subst q
  rfl


private theorem two_le_supercriticalExponent :
    (2 : ENNReal) ≤ ENNReal.ofReal (((2*n : ℕ) : ℝ)) := by
  have hn : 0 < n := Fact.out
  have h : (2 : ℝ) ≤ ((2*n : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2*n by omega)
  calc
    (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

local instance supercriticalExponentFact :
    Fact (1 ≤ ENNReal.ofReal (((2*n : ℕ) : ℝ))) :=
  ⟨le_trans (by norm_num : (1 : ENNReal) ≤ 2) two_le_supercriticalExponent⟩

theorem exists_supercritical_sobolev_source_operator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hopen : IsOpen Ω) (hΩ : C2BoundaryAtlas n Ω) (k : ℕ)
    (T : E →L[ℝ] DerivLp n 2 Ω)
    (hreg : ∀ f : E, ∃ U : W^{k+n+1,2}(Ω), wkpBaseCoordinateCLM U = T f) :
    ∃ L : E →L[ℝ] W^{k+1,ENNReal.ofReal (((2*n : ℕ) : ℝ))}(Ω),
      (∀ f, baseRepresentative (L f)
        =ᵐ[domainMeasure n Ω] (T f : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ f, ‖L f‖ ≤ B * ‖f‖ := by
  letI : Boundary.C1ExtensionAtlas n Ω := hΩ.toC1ExtensionAtlas
  letI : IsFiniteMeasure (domainMeasure n Ω) :=
    isFiniteMeasure_domainMeasure_of_isBounded hΩ.toC1ExtensionAtlas.bounded
  have hmem : ∀ f : E, ∃ V : W^{k+1,ENNReal.ofReal (((2*n : ℕ) : ℝ))}(Ω),
      baseRepresentative V =ᵐ[domainMeasure n Ω]
        (T f : EuclideanSpace ℝ (Fin n) → ℝ) := by
    intro f
    obtain ⟨U,hU⟩ := hreg f
    obtain ⟨V,hV⟩ := exists_supercriticalSobolevJet hΩ k U
    have hexponent : (((2*n : ℕ) : NNReal) : ENNReal) =
        ENNReal.ofReal (((2*n : ℕ) : ℝ)) := by norm_num
    refine ⟨castExponentGraph hexponent V,?_⟩
    rw [baseRepresentative_castExponentGraph]
    have hUae : baseRepresentative U =ᵐ[domainMeasure n Ω]
        (T f : EuclideanSpace ℝ (Fin n) → ℝ) := by
      change (wkpBaseCoordinateCLM U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
      rw [hU]
    exact hV.trans hUae
  obtain ⟨L,hL⟩ := exists_sobolevLift_from_base_membership
    hopen two_le_supercriticalExponent T hmem
  refine ⟨L,?_,‖L‖+1,by positivity,?_⟩
  · intro f
    have he : sobolevL2Base two_le_supercriticalExponent (L f) = T f :=
      DFunLike.congr_fun hL f
    exact (sobolevL2Base_apply_ae two_le_supercriticalExponent (L f)).symm.trans
      (Filter.EventuallyEq.of_eq
        (congrArg (fun u : DerivLp n 2 Ω =>
          (u : EuclideanSpace ℝ (Fin n) → ℝ)) he))
  · intro f
    exact (L.le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg f))

end WeightedCalderon.SobolevLift
end
