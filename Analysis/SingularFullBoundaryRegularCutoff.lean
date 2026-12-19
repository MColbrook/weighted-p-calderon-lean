module
public import SingularPhysicalCutoffIndependence
public import BoundaryExteriorAccessibility
public import SourceExtension

/-! Source-selected regular cutoffs for the entire physical frontier.
Actual compact boundary geometry and closure-continuity of the true
nonvanishing boundary field construct a positive INTERIOR regular band.
The physical cutoff is the identity on every genuine H1/2 datum.
The proved AE extension identity then removes all wider-cutoff and band
choices from the singular physical form. No global singular tensor cap,
critical-set nullity or arbitrary H10 admissibility is supplied.
New assembly Codex AI; actual accessibility,
smooth separation, trace and singular projection attributions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Filter Set Metric TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.Accessibility
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_singular_full_boundary_regular_cutoff
    (D : SmoothBoundedDomain (m+1)) (a : Space (m+1) → Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))) (hδ : 0<δ),IsOpen V ∧
      frontier (D.carrier : Set (Space (m+1)))⊆V ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖) ∧
      ∃ χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport χ.toFun⊆V ∧
        (∀ x∈frontier (D.carrier : Set (Space (m+1))),χ.toFun x=1) ∧
        (∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ.toFun → δ≤‖a x‖) ∧
        physicalBoundaryCutoff D χ.toFun χ.contDiff χ.hasCompactSupport=
          ContinuousLinearMap.id ℝ (BoundaryData D 2) := by
  let K := frontier (D.carrier : Set (Space (m+1)))
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (D.bounded.closure.subset frontier_subset_closure)
  have hKA : K⊆exteriorAccessible D.carrier a := fun x hx =>
    boundary_mem_exteriorAccessible D a ha x hx (hne x hx)
  obtain ⟨δ,hδ,V,hV,hKV,_hVc,_hVA,hband⟩ :=
    exists_compact_exterior_accessible_window D.carrier a K hK hKA
  obtain ⟨c,P,hc,hcc,hcV,hP,hKP,hPV,hcone,_hcRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K V hK hV hKV
  let χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨c,hc,hcc,subset_univ _⟩
  have hone : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ.toFun x=1 :=
    fun x hx => hcone (hKP hx)
  have hwindow : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ.toFun → δ≤‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    intro hxs
    exact hband x ⟨hx,hcV hxs⟩
  exact ⟨δ,V,hδ,hV,hKV,hband,χ,hcV,hone,hwindow,
    physicalBoundaryCutoff_eq_id_of_one_on_frontier D c hc hcc hone⟩

theorem regularPhysicalBoundaryForm_eq_of_one_on_frontier_ae
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (C δ₁ δ₂ : ℝ) (hC : 0≤C) (hδ₁ : 0<δ₁) (hδ₂ : 0<δ₂)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0≤γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C)
    (χ₁ χ₂ : Space (m+1) → ℝ)
    (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₁c : HasCompactSupport χ₁) (hχ₂c : HasCompactSupport χ₂)
    (hwindow₁ : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ₁ → δ₁≤‖a x‖)
    (hwindow₂ : ∀ᵐ x ∂domainMeasure D.carrier,x∈tsupport χ₂ → δ₂≤‖a x‖)
    (hone₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ₁ x=1)
    (hone₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),χ₂ x=1) :
    regularPhysicalBoundaryForm D hp hp2 C δ₁ hC hδ₁ γ a hγm ham hγnonneg hγhi χ₁ hχ₁ hχ₁c=
      regularPhysicalBoundaryForm D hp hp2 C δ₂ hC hδ₂ γ a hγm ham hγnonneg hγhi χ₂ hχ₂ hχ₂c := by
  exact regularPhysicalBoundaryForm_eq_of_physical_cutoff_eq_ae D hp hp2 C δ₁ δ₂ hC hδ₁ hδ₂
    γ a hγm ham hγnonneg hγhi χ₁ χ₂ hχ₁ hχ₂ hχ₁c hχ₂c hwindow₁ hwindow₂
    ((physicalBoundaryCutoff_eq_id_of_one_on_frontier D χ₁ hχ₁ hχ₁c hone₁).trans
      (physicalBoundaryCutoff_eq_id_of_one_on_frontier D χ₂ hχ₂ hχ₂c hone₂).symm)

end WeightedCalderon.WeakProblem
