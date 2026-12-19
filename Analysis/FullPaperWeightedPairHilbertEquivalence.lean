module
public import FullPaperExteriorClosedJetHilbertSpace
public import FullPaperWeightedBoundaryLiftPrimitives
/-! Exact linear isometries retain the SAME entire interior weighted space
and full exterior jet kernel before transporting enlarged forms/sources.
No state, equation, restricted test class or new inverse is input. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.PhysicalExterior
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}

def nativeWeightedInteriorEquiv (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a) :
    M.toSubmodule ≃ₗᵢ[ℝ] weightedGradientSpace D.carrier p γ a where
  toLinearEquiv :=
    { toFun := fun v => ⟨v.val,by rw [←hM]; exact v.property⟩
      invFun := fun v => ⟨v.val,by rw [hM]; exact v.property⟩
      left_inv := fun v => by apply Subtype.ext; rfl
      right_inv := fun v => by apply Subtype.ext; rfl
      map_add' := fun v w => by apply Subtype.ext; rfl
      map_smul' := fun c v => by apply Subtype.ext; rfl }
  norm_map' := fun v => rfl

theorem nativeWeightedInteriorEquiv_apply_val (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a) (v : M.toSubmodule) :
    (nativeWeightedInteriorEquiv D γ a M hM v).val=v.val := rfl

theorem nativeWeightedInteriorEquiv_symm_val (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (v : weightedGradientSpace D.carrier p γ a) :
    ((nativeWeightedInteriorEquiv D γ a M hM).symm v).val=v.val := rfl

def nativeWeightedPairJetEquiv (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    (partialDirichletH1 Ω S×M.toSubmodule) ≃ₗᵢ[ℝ]
      ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a) := by
  letI := A
  let eJ := nativeExteriorJetEquiv Ω A S
  let eM := nativeWeightedInteriorEquiv D γ a M hM
  refine { toLinearEquiv := eJ.toLinearEquiv.prodCongr eM.toLinearEquiv
           norm_map' := ?_ }
  intro v
  change max ‖eJ v.1‖ ‖eM v.2‖=max ‖v.1‖ ‖v.2‖
  rw [eJ.norm_map,eM.norm_map]

theorem nativeWeightedPairJetEquiv_apply (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    ∀ v : partialDirichletH1 Ω S×M.toSubmodule,
      nativeWeightedPairJetEquiv D γ a Ω A S M hM v=
        (nativeExteriorJetEquiv Ω A S v.1,nativeWeightedInteriorEquiv D γ a M hM v.2) := by
  intro v
  rfl

end PalomarPaper
