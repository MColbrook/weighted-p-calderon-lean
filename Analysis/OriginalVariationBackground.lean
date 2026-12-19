module
public import OriginalNoncriticalBoundarySmoothScalar
public import SuperquadraticBoundaryTheorem
public import SingularSmoothCollarLiftMinimum
/-! ONE actual original smooth-data background, before all patches/directions.
Original nonlinear C1 and noncritical infinity are CONSTRUCTED by the
genuine source theorem. Actual gradient continuity and equality of the
geometric trace of the SAME representative are derived. Codex AI;
attributed original regularity and true trace uniqueness are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

theorem exists_original_variation_background
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u : X → ℝ) (a : X → X) (hu : IsWeakSolution D.carrier p γ u a)
    (ht : SameTrace D.carrier p u f0 a (gradient f0)) :
    ∃ (F : X → ℝ) (β Cu : NNReal)
      (hF : ContDiff ℝ 1 F)
      (hweak : IsWeakSolution D.carrier p γ F (gradient F))
      (ha : ContinuousOn (gradient F) (closure (D.carrier : Set X))),
      0<β ∧ β<1 ∧ HasCompactSupport F ∧
      HolderWith Cu β (fderiv ℝ F) ∧
      EqOn F f0 (frontier (D.carrier : Set X)) ∧
      F=ᵐ[domainMeasure D.carrier]u ∧
      gradient F=ᵐ[domainMeasure D.carrier]a ∧
      SameTrace D.carrier p F f0 (gradient F) (gradient f0) ∧
      ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)∩{x | gradient F x≠0}) ∧
      (∀ (K : Set X),IsCompact K → K⊆frontier (D.carrier : Set X) →
        (∀ P∈K,gradient F P≠0) →
        ∃ (V : Set X) (Ψ : X → ℝ),
          IsOpen V ∧ K⊆V ∧ V⊆{x | gradient F x≠0} ∧
          ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
          tsupport Ψ⊆{x | gradient F x≠0} ∧
          EqOn Ψ F (closure (D.carrier : Set X)∩V) ∧
          EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩V) ∧
          ∀ x∈V,gradient Ψ x≠0) ∧
      ∀ (B : BoundaryData D p),
        geometricTrace D hu.2.1=boundaryValue D B →
        geometricTrace D hweak.2.1=boundaryValue D B := by
  obtain ⟨F,β,Cu,hβ,hβ1,hF,hFc,hFH,hEq,hFAE,hGAE,hweak,hTrace,hReg,hLocal⟩ :=
    exists_original_noncritical_boundary_smooth_scalar_representative
      D hn p hp γ hγ f0 hf0 u a hu ht
  have hGrad : Continuous (gradient F) := by
    change Continuous (fun x =>
      (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ F x))
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp
      (hF.continuous_fderiv (by norm_num))
  have ha : ContinuousOn (gradient F) (closure (D.carrier : Set X)) :=
    hGrad.continuousOn
  refine ⟨F,β,Cu,hF,hweak,ha,hβ,hβ1,hFc,hFH,hEq,hFAE,hGAE,hTrace,hReg,hLocal,?_⟩
  intro B hB
  have hfMem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens X) (subset_univ _) f0 hf0.contDiffOn
  have hSame := sameTrace_of_same_extension hp hweak.2.1 hu.2.1 hfMem hTrace ht
  exact ((geometricTrace_eq_iff_sameTrace D hweak.2.1 hu.2.1).mpr hSame).trans hB

end WeightedCalderon.WeakProblem
