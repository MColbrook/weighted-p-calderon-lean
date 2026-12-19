module
public import production_contract_full.SingularAffineVocabulary
public import FullPaperSingularWeightedGradientSourceBridge
public import FullPaperSingularH01AdmissibleBridge
public import FullPaperWeightedAffineMinimumBridge
/-! A pure singular affine minimizer is realized by its SAME genuine H01
critical finite-energy corrector. The actual completion representation
constructs the corrector; no scalar realization is supplied as a hypothesis. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem singular_affine_minimizer_has_H01_corrector
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a h : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,c ≤ γ x)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖ ≤ N)
    (G r : Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hG : (G : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
      fun x => linearizedSqrtAction p (γ x) (a x) (h x))
    (hr : IsWeightedAffineMinimizer D.carrier p γ a h r) :
    ∃ W : H01 D.carrier,
      IsWeightedCorrection D.carrier p γ a (h01Base W) (h01Gradient W) ∧
      (r : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
        (fun x => linearizedSqrtAction p (γ x) (a x) (h x+h01Gradient W x)) ∧
      ‖r‖^2=singularAffineEnergy D.carrier p γ a h W := by
  have hz := (weightedAffineClass_mem_iff D.carrier p γ a h G hG r).mp hr.1
  have hRange : r-G∈weightedGradientRange D.carrier p γ a := by
    rw [weightedGradientRange_eq_singular_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound]
    change r-G∈(SingularCompletion.weightedGradientClosure hp γ a hγm ham
      (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le))).toSubmodule
    rw [←weightedGradientSpace_eq_singular_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound]
    exact hz
  obtain ⟨w,h0,hCorr0,hField⟩ := hRange
  have hClass : MemW1p D.carrier 2 w h0 ∧ HasZeroTrace D.carrier 2 w h0 ∧
      (∀ᵐ x ∂domainMeasure D.carrier,a x=0 → h0 x=0) ∧
      Integrable (fun x => γ x*‖a x‖^(p-2)*‖h0 x‖^2) (domainMeasure D.carrier) := by
    simpa only [IsWeightedCorrection,if_pos hp2] using hCorr0
  obtain ⟨Wn,_hBase,hGrad⟩ := WeakProblem.exists_H10_of_memW12_hasZeroTrace
    (toSourceDomain D) ((memW1p_iff_source D.carrier 2 w h0).mp hClass.1) hClass.2.1
  let W : H01 D.carrier := ofNativeH01 Wn
  have hGw : h01Gradient W =ᵐ[domainMeasure D.carrier]h0 := by
    have ht := h01Gradient_eq_native_ae W
    have hTrip : toNativeH01 W=Wn := toNative_ofNative_H01 Wn
    rw [hTrip] at ht
    exact ht.trans hGrad
  have hCorr : IsWeightedCorrection D.carrier p γ a (h01Base W) (h01Gradient W) := by
    simp only [IsWeightedCorrection,if_pos hp2]
    refine ⟨h1_memW1p D.carrier W.val,W.property,?_,?_⟩
    · filter_upwards [hGw,hClass.2.2.1] with x hx hc0 hax
      exact hx.trans (hc0 hax)
    · apply hClass.2.2.2.congr
      filter_upwards [hGw] with x hx
      rw [hx]
  have hRaw : (r : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]
      fun x => linearizedSqrtAction p (γ x) (a x) (h x+h01Gradient W x) := by
    filter_upwards [hField,hGw,hG,Lp.coeFn_sub r G] with x hFx hwx hGx hDx
    have hWfield : tensorSqrt p (γ x) (a x) (h01Gradient W x)=r x-G x := by
      have hF0 : (r-G) x=tensorSqrt p (γ x) (a x) (h0 x) := by
        simpa only [tensorSqrt_apply,linearizedSqrtAction] using! hFx
      exact (congrArg (fun v : Space (m+1) => tensorSqrt p (γ x) (a x) v) hwx).trans
        (hF0.symm.trans hDx)
    have hGfield : tensorSqrt p (γ x) (a x) (h x)=G x := by
      simpa only [tensorSqrt_apply,linearizedSqrtAction] using! hGx.symm
    have he : tensorSqrt p (γ x) (a x) (h x+h01Gradient W x)=r x := by
      calc
        _ = tensorSqrt p (γ x) (a x) (h x)+tensorSqrt p (γ x) (a x) (h01Gradient W x) :=
          map_add _ _ _
        _ = G x+(r x-G x) := congrArg₂ (fun v w : Space (m+1) => v+w) hGfield hWfield
        _ = r x := by abel
    simpa only [tensorSqrt_apply,linearizedSqrtAction] using! he.symm
  refine ⟨W,hCorr,hRaw,?_⟩
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hRaw,hγlo] with x hx hγx
  rw [hx]
  have hNonneg : 0 ≤ γ x := (lt_of_lt_of_le hc hγx).le
  exact (show
    ⟪linearizedSqrtAction p (γ x) (a x) (h x+h01Gradient W x),
      linearizedSqrtAction p (γ x) (a x) (h x+h01Gradient W x)⟫_ℝ=
      ⟪h x+h01Gradient W x,fluxDerivative p (γ x) (a x) (h x+h01Gradient W x)⟫_ℝ by
    simpa only [tensorSqrt_apply,linearizedSqrtAction,fluxDerivative_eq_source] using!
      (tensorSqrt_inner p (γ x) hp hNonneg (a x)
        (h x+h01Gradient W x) (h x+h01Gradient W x)))

end PalomarPaper
end
