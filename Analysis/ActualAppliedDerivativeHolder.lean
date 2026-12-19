module
public import ActualJointFluxDerivativeHolder
/-! An actual Holder family of linear operators applied to an actual Holder
field remains Holder on a compact set. Both needed norm bounds are DERIVED
from their real continuous compact images. This closes the variable tangent
gradient term in the normal-flux chain rule; no operator/vector bound
certificate is supplied. Reuse: attributed Mathlib compactness and the project
bounded bilinear Holder proof. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem exists_actual_applied_operator_holder_on_compact
    {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set X) (hK : IsCompact K)
    (D : X → (E →L[ℝ] F)) (V : X → E)
    (CD CV β : ℝ≥0) (hβ : 0 < β)
    (hD : HolderOnWith CD β D K) (hV : HolderOnWith CV β V K) :
    ∃ C : ℝ≥0,HolderOnWith C β (fun x => D x (V x)) K := by
  obtain ⟨d,hd⟩ := hK.exists_bound_of_continuousOn (hD.continuousOn hβ)
  obtain ⟨v,hv⟩ := hK.exists_bound_of_continuousOn (hV.continuousOn hβ)
  let MD : ℝ≥0 := ⟨max d 0,le_max_right _ _⟩
  let MV : ℝ≥0 := ⟨max v 0,le_max_right _ _⟩
  have hMD : ∀ x ∈ K,‖D x‖ ≤ (MD : ℝ) :=
    fun x hx => (hd x hx).trans (le_max_left _ _)
  have hMV : ∀ x ∈ K,‖V x‖ ≤ (MV : ℝ) :=
    fun x hx => (hv x hx).trans (le_max_left _ _)
  let A : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  have h := holderOnWith_bilinear_of_bounds A K D V CD CV MD MV β hD hV hMD hMV
  exact ⟨‖A‖₊*(MD*CV+MV*CD),by simpa only [A,ContinuousLinearMap.id_apply] using h⟩

end WeightedCalderon.CriticalRegularity
