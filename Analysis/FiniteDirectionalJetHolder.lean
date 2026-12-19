module
public import FiniteOrderActualHolderComposition
/-! Genuine finite-order directional jet Holder transport. The actual
(r+1)-jet of f controls the actual r-jet of x ↦ Df(x)v, through right
currying and a bounded evaluation map. This applies to scalar matrix/load
entries and VECTOR gradient readings, including r=0. No lower jet budget,
directional derivative reading or higher regularity is assumed.
Codex AI; the attributed finite composition theorem, Mathlib actual
Frechet derivative/currying and continuous linear evaluation are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_directional_top_jet_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : E→F) (hf : ContDiff ℝ (r+1) f) (v : E)
    (C a : NNReal) (ha : a≤1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ (r+1) f) K) :
    ∃ A : NNReal,
      ContDiff ℝ r (fun x => fderiv ℝ f x v) ∧
      HolderOnWith A a (iteratedFDeriv ℝ r (fun x => fderiv ℝ f x v)) K := by
  let B : (E→L[ℝ] F)→L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hD : ContDiff ℝ r (fderiv ℝ f) :=
    hf.fderiv_right (m := r) (by simp)
  have hDH : HolderOnWith C a (iteratedFDeriv ℝ r (fderiv ℝ f)) K :=
    (actual_holderOn_iteratedFDeriv_fderiv_iff r f K C a).mpr hTop
  obtain ⟨A,hA⟩ := exists_actual_finite_order_comp_top_jet_holder
    r K hK hConv (fderiv ℝ f) B hD B.contDiff C a ha hDH
  refine ⟨A,?_,?_⟩
  · change ContDiff ℝ r (B ∘ fderiv ℝ f)
    exact B.contDiff.comp hD
  · exact hA

end WeightedCalderon.CriticalRegularity
