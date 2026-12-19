module
public import production_contract_full.BoundarySobolevSmoothingStatements
public import FullPaperBoundaryH12NormBridge
public import FullPaperBoundaryH12FormBridge
public import BoundarySobolevDualExtension
/-! Actual linear/AE and norm transport on EVERY rough H12 input,
and genuine strong-dual transport along a base-preserving equivalence.
Codex AI; complete physical trace and Mathlib
CLM/dual calculus are reused, not supplied as output certificates. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.BoundarySobolev
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1≤ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩

theorem native_boundary_map_is_H12_linear {m : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : SmoothBoundedDomain (m+1))
    (L : BoundaryData (toSourceDomain D) (2:ℝ) →L[ℝ] Y) :
    IsBoundaryH12Linear D (fun f => L (boundaryH12NativeDatum D f)) := by
  refine ⟨?_,?_,?_⟩
  · intro f g hf hg
    change L (boundaryH12NativeDatum D (f+g))=
      L (boundaryH12NativeDatum D f)+L (boundaryH12NativeDatum D g)
    rw [(memBoundaryH12_add_and_datum D f g hf hg).2,map_add]
  · intro c f hf
    change L (boundaryH12NativeDatum D (c • f))=c • L (boundaryH12NativeDatum D f)
    rw [(memBoundaryH12_smul_and_datum D c f hf).2,map_smul]
  · intro f g hf hg hfg
    change L (boundaryH12NativeDatum D f)=L (boundaryH12NativeDatum D g)
    rw [boundaryH12NativeDatum_eq_of_ae D f g hf hg hfg]

theorem exists_native_boundary_map_atlas_norm_bound {m : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (L : BoundaryData (toSourceDomain D) (2:ℝ) →L[ℝ] Y) :
    ∃ C : ℝ,0<C ∧ ∀ f,MemBoundaryH12 D f →
      ‖L (boundaryH12NativeDatum D f)‖≤C*boundaryH12AtlasNorm D A f := by
  obtain ⟨C,hC,hBound⟩ := exists_native_boundaryH12_norm_bound D A
  refine ⟨(‖L‖+1)*(C+1),mul_pos (by positivity) (by linarith),?_⟩
  intro f hf
  have hn := hBound (boundaryH12NativeDatum D f) f (boundaryH12NativeDatum_value D f hf)
  have hN : 0≤boundaryH12AtlasNorm D A f := by
    unfold boundaryH12AtlasNorm localH12Norm
    positivity
  calc
    ‖L (boundaryH12NativeDatum D f)‖≤‖L‖*‖boundaryH12NativeDatum D f‖ := L.le_opNorm _
    _ ≤ ‖L‖*(C*boundaryH12AtlasNorm D A f) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg L)
    _ ≤ (‖L‖+1)*(C+1)*boundaryH12AtlasNorm D A f := by
      nlinarith [norm_nonneg L]

def transportedStrongDualEndomorphism
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : E ≃L[ℝ] H) (T : StrongDual ℝ E →L[ℝ] E) :
    StrongDual ℝ H →L[ℝ] H :=
  e.toContinuousLinearMap.comp (T.comp (strongDualPullback e.toContinuousLinearMap))

theorem transportedStrongDualEndomorphism_on_L2
    {E H X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (bE : E →L[ℝ] X) (bH : H →L[ℝ] X)
    (e : E ≃L[ℝ] H) (hBase : ∀ x,bH (e x)=bE x)
    (T : StrongDual ℝ E →L[ℝ] E) (f : X) :
    transportedStrongDualEndomorphism e T (l2ToSobolevDual bH f)=
      e (T (l2ToSobolevDual bE f)) := by
  have he :
      strongDualPullback e.toContinuousLinearMap (l2ToSobolevDual bH f)=
        l2ToSobolevDual bE f := by
    ext x
    change inner ℝ f (bH (e x))=inner ℝ f (bE x)
    rw [hBase x]
  simp only [transportedStrongDualEndomorphism,ContinuousLinearMap.comp_apply,he]
  rfl

theorem transportedStrongDualEndomorphism_bound
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : E ≃L[ℝ] H) (T : StrongDual ℝ E →L[ℝ] E) :
    ∃ C : ℝ,0<C ∧ ∀ F : StrongDual ℝ H,
      ‖transportedStrongDualEndomorphism e T F‖≤C*‖F‖ := by
  let R := transportedStrongDualEndomorphism e T
  refine ⟨‖R‖+1,by positivity,fun F => ?_⟩
  exact (R.le_opNorm F).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (norm_nonneg F))

end PalomarPaper
end
