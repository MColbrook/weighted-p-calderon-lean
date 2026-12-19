module
public import production_contract_full.WeightedGreenSourceStatements
public import FullPaperH01SourceBridge
public import SmoothTestRestriction
/-! Exact pure weak-jet transport of genuine bounded H1 readouts.
No regularity or readout conclusion is supplied to a final source theorem. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory SobolevSpace.GraphSpace
open WeightedCalderon.SuperquadraticSource
open scoped ENNReal InnerProductSpace Sobolev
local instance : Fact (1 <= (2 : ENNReal)) := ⟨by norm_num⟩
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isBoundedHkMap_of_native_clm {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n k : ℕ}
    (V : Set (Space n)) (I : X →L[ℝ] WkpSpaceOn n k 2 V) :
    IsBoundedHkMap V (fun x => ofNativeHk (I x)) := by
  refine ⟨?_,?_,‖I‖,norm_nonneg I,?_⟩
  · intro x y
    change (I (x+y)).val=(I x).val+(I y).val
    rw [map_add]
    rfl
  · intro c x
    change (I (c • x)).val=c • (I x).val
    rw [map_smul]
    rfl
  · intro x
    change ‖I x‖≤‖I‖*‖x‖
    exact I.le_opNorm x

theorem isWeightedLocalReadout_of_native {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : weightedGradientSpace D.carrier p gamma a →L[ℝ] H¹(V))
    (e : SmoothTest D.carrier → weightedGradientSpace D.carrier p gamma a)
    (hE : ∀ phi,
      ((e phi).val : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        fun x => linearizedSqrtAction p (gamma x) (a x) (gradient phi.toFun x))
    (hi : ∀ phi,I (e phi)=testRestriction (toSourceDomain D) V hV phi) :
    IsWeightedLocalReadout D p gamma a V (fun z => ofNativeHk (I z)) := by
  refine ⟨isBoundedHkMap_of_native_clm V I,?_⟩
  intro phi z hz
  have he : z=e phi := by
    apply Subtype.ext
    exact Lp.ext (hz.trans (hE phi).symm)
  subst z
  dsimp only
  rw [hi phi]
  refine ⟨?_,?_⟩
  · simpa only [hkBase_eq_native,toNative_ofNative_Hk] using!
      testRestrictionFun_base (toSourceDomain D) V phi
  · have hg := h1Gradient_eq_native_ae
      (ofNativeHk (testRestriction (toSourceDomain D) V hV phi))
    apply hg.trans
    simpa only [toNative_ofNative_Hk] using!
      testRestrictionFun_gradient (toSourceDomain D) V phi

end PalomarPaper
end
