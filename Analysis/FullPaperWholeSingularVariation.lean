module
public import production_contract_full.BoundaryVariationStatements
public import FullPaperCompactBoundaryLiftIndependence
public import ActualClosedTangentScalarReading
public import SourceExtension
/-! A regular ENTIRE frontier has one genuine positive collar and one cutoff
equal to one on a neighbourhood of the whole frontier. The resulting bounded
form has the actual unlocalized energy variation for every smooth boundary
direction and every Sobolev extension. Empty auxiliary compact sets are allowed. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_whole_singular_boundary_variation
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (γ f0 w : Space (m+1) → ℝ) (hw : ContDiff ℝ 1 w)
    (hNE : ∀ P∈frontier (D.carrier : Set (Space (m+1))),gradient w P≠0)
    (hLocal : ∀ (O : Set (Space (m+1))),IsOpen O → ∀ δ : ℝ,0 < δ →
      (∀ x∈(D.carrier : Set (Space (m+1)))∩O,δ≤‖gradient w x‖) →
      ∀ η : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        tsupport η.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O →
        ∃ B : (frontier (D.carrier : Set (Space (m+1))) → ℝ) →
          (frontier (D.carrier : Set (Space (m+1))) → ℝ) → ℝ,
          HasLocalizedSingularBoundaryVariation D p γ f0 (gradient w) O η.toFun B) :
    HasWholeSingularBoundaryVariation D p γ f0 w := by
  let Γ := frontier (D.carrier : Set (Space (m+1)))
  have hΓc : IsCompact Γ :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hGrad := CriticalRegularity.actual_gradient_continuous_of_C1 w hw
  obtain ⟨δ,hδ,hΓδ⟩ : ∃ δ : ℝ,0 < δ ∧ ∀ x∈Γ,δ < ‖gradient w x‖ := by
    by_cases hne : Γ.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hΓc.exists_isMinOn hne hGrad.norm.continuousOn
      have hp0 : 0 < ‖gradient w x‖ := norm_pos_iff.mpr (hNE x hx)
      exact ⟨‖gradient w x‖/2,half_pos hp0,fun y hy => (half_lt_self hp0).trans_le (hmin hy)⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hne ⟨x,hx⟩)⟩
  let O := {x : Space (m+1) | δ < ‖gradient w x‖}
  have hO : IsOpen O := isOpen_lt continuous_const hGrad.norm
  have hΓO : Γ⊆O := hΓδ
  obtain ⟨η,V,hη,hηc,hηO,hV,hΓV,hVO,hOne,_hRange⟩ :=
    Extension.exists_cutoff_one_near_compact Γ O hΓc hO hΓO
  let ηT : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))) :=
    ⟨η,hη,hηc,subset_univ _⟩
  have hBand : ∀ x∈(D.carrier : Set (Space (m+1)))∩O,δ≤‖gradient w x‖ :=
    fun _ hx => hx.2.le
  obtain ⟨B,hB⟩ := hLocal O hO δ hδ hBand ηT (fun x hx => hηO hx.1)
  refine ⟨O,V,δ,ηT,B,hO,hV,hΓV,hVO,hδ,hBand,hηO,hOne,hB,?_⟩
  intro K H hH hMemH hSame
  apply (hB.2.2 K).1 H hH hMemH
  let ψ := TestFunction.mul ηT K
  have hEq : EqOn K.toFun ψ.toFun (frontier (D.carrier : Set (Space (m+1)))) := by
    intro x hx
    change K x=η x*K x
    rw [hOne (hΓV hx),one_mul]
  exact sameTrace_compact_replacement D hp H hH hMemH K ψ hEq hSame

end PalomarPaper
end
