module
public import production_contract_full.CoupledExteriorVocabulary
public import FullPaperSmoothBoundaryH12Bridge
public import FullPaperProjectedWeightedCostBridge
/-! The same native weighted lift on the full rough H^(1/2) carrier:
linearity, surface-AE invariance, every-atlas bounds and the literal affine
minimum. These Hilbert facts reuse the attributed actual trace/projection.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def boundaryLiftOfNative {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (K : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ) :
    Lp (Space (m+1)) 2 (domainMeasure D.carrier) :=
  K (boundaryH12NativeDatum D f)

theorem weightedLiftCost_eq_native_projected {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ) :
    weightedLiftCost D p γ a (boundaryLiftOfNative D K f)=
      boundaryH12FormOfNative D (HilbertBoundary.projectedBoundaryForm M K) f f := by
  let G := boundaryLiftOfNative D K f
  let r := HilbertAffine.residualProjection M G
  have hr : r-G∈weightedGradientSpace D.carrier p γ a := by
    rw [←hM]
    exact HilbertAffine.residualProjection_mem M G
  have hLeast : IsLeast {q : ℝ | ∃ z : Lp (Space (m+1)) 2
      (domainMeasure D.carrier),z-G∈weightedGradientSpace D.carrier p γ a ∧
        q=‖z‖^2} (‖r‖^2) := by
    refine ⟨⟨r,hr,rfl⟩,?_⟩
    rintro q ⟨z,hz,rfl⟩
    have hz' : z-G∈M := by
      change z-G∈M.toSubmodule
      rw [hM]
      exact hz
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (HilbertAffine.residualProjection_minimal M G z hz').1
  exact hLeast.csInf_eq.trans
    (HilbertBoundary.boundaryForm_self
      ((HilbertAffine.residualProjection M).comp K)
      (boundaryH12NativeDatum D f)).symm

theorem weightedAffineClass_mem_of_residual_eq {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n→ℝ) (a h : Space n→Space n)
    (M : ClosedSubmodule ℝ (Lp (Space n) 2 (domainMeasure Ω)))
    (hM : M.toSubmodule=weightedGradientSpace Ω p γ a)
    (G H : Lp (Space n) 2 (domainMeasure Ω))
    (hH : (H : Space n→Space n)=ᵐ[domainMeasure Ω]
      fun x => linearizedSqrtAction p (γ x) (a x) (h x))
    (he : HilbertAffine.residualProjection M G=
      HilbertAffine.residualProjection M H) :
    G∈weightedAffineClass Ω p γ a h := by
  apply (weightedAffineClass_mem_iff Ω p γ a h H hH G).mpr
  rw [←hM]
  have h := M.toSubmodule.sub_mem
    (HilbertAffine.residualProjection_mem M H)
    (HilbertAffine.residualProjection_mem M G)
  rw [←he] at h
  convert h using 1 <;> abel

theorem isWeightedBoundaryLift_of_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : WeakProblem.BoundaryData (toSourceDomain D) (2 : ℝ) →L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hCost : ∀ f,MemBoundaryH12 D f →
      boundaryH12FormOfNative D (HilbertBoundary.projectedBoundaryForm M K) f f=B f f)
    (hClassical : ∃ χ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
      EqOn χ.toFun (fun _ => 1) (frontier (D.carrier : Set (Space (m+1)))) ∧
      (∀ x∈closure (D.carrier : Set (Space (m+1)))∩tsupport χ.toFun,a x≠0) ∧
      ∀ φ : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        boundaryLiftOfNative D K (fun x => φ (x : Space (m+1)))∈
          weightedAffineClass D.carrier p γ a (gradient (fun x => χ x*φ x))) :
    IsWeightedBoundaryLift D p γ a B (boundaryLiftOfNative D K) := by
  refine ⟨?_,?_,?_,?_,hClassical,?_⟩
  · intro f g hf hg
    unfold boundaryLiftOfNative
    rw [(memBoundaryH12_add_and_datum D f g hf hg).2,map_add]
  · intro c f hf
    unfold boundaryLiftOfNative
    rw [(memBoundaryH12_smul_and_datum D c f hf).2,map_smul]
  · intro f g hf hg hfg
    unfold boundaryLiftOfNative
    rw [boundaryH12NativeDatum_eq_of_ae D f g hf hg hfg]
  · intro A
    obtain ⟨C,hC,hBound⟩ := exists_native_boundaryH12_norm_bound D A
    have hK0 : (0 : ℝ)≤‖K‖ := by
      simpa only [] using! (norm_nonneg K)
    refine ⟨‖K‖*C,mul_nonneg hK0 hC,?_⟩
    intro f hf
    exact (K.le_opNorm _).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (hBound (boundaryH12NativeDatum D f) f
          (boundaryH12NativeDatum_value D f hf)) hK0)
  · intro f hf
    exact (weightedLiftCost_eq_native_projected D p γ a M hM K f).trans (hCost f hf)

end PalomarPaper
end
