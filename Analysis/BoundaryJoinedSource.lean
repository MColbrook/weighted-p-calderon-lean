module

public import BoundaryJoinedRegular
public import SuperquadraticUnionH1
public import WindowFullSource
public import SuperquadraticRegularEquation

/-! Actual source Riesz construction on the manuscript's full union R_*
of regular components joined to a noncritical boundary patch. Actual
smooth-boundary geometry and finite anchored covers supply the local H1
representatives, including compact sets meeting multiple components.
The resulting bounded source operator has the literal integrable all-form
Riesz pairing, unique weighted form value, and original local weak PDE.
Only fixed-background continuity/bounds are displayed; global nonlinear
C1alpha and a Green distribution kernel are not asserted here.
New bridge: Codex AI; reusable proofs are attributed in imports. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m + 1)))))
    (Γ : Set (Space (m + 1)))
    (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m + 1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem exists_boundaryJoined_representative
    (K : Set (Space (m + 1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    ∃ V : Set (Space (m + 1)), ∃ hV : IsOpen V,
      K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ Rstar ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) ∧
        ∃ B : ℝ, 0 < B ∧ ∀ z, ‖I z‖ ≤ B * ‖z‖ := by
  obtain ⟨δ,hδ,V,hV,hKV,hVc,hVR,hwindow⟩ :=
    exists_compact_boundary_joined_window D a haCont Γ hΓ hΓne K hK hKR
  have hVU := hVR.trans (boundaryJoinedRegular_subset_exteriorAccessible D a haCont Γ hΓ hΓne)
  refine ⟨V,hV,hKV,hVc,hVR,
    localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV, ?_, ?_⟩
  · intro φ
    exact union_localH1Representative_on_test D c C N δ hp hc hC hN hδ γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi V hV hVc hVU hwindow φ
  · exact exists_union_localH1Representative_norm_bound D c C N δ hp hc hC hN hδ γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi V hV hVc hVU hwindow

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem exists_boundaryJoined_source_operator
    (K : Set (Space (m + 1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) :
    ∃ V : Set (Space (m + 1)), ∃ hV : IsOpen V,
      K ⊆ V ∧ closure V ⊆ Rstar ∧
      ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
        (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) ∧
        ∃ T : Source →L[ℝ] (M).toSubmodule,
          ∀ F : Source, (∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0) →
            (∀ z : (M).toSubmodule,
              Integrable (fun x => F x * wkpBaseCoordinateCLM (I z) x) (domainMeasure D.carrier) ∧
              ⟪T F,z⟫_ℝ = ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier) ∧
            (∀ φ : SmoothTest D.carrier, ⟪T F,e φ⟫_ℝ =
              ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
            ∀ r : (M).toSubmodule,
              (∀ φ : SmoothTest D.carrier, ⟪r,e φ⟫_ℝ =
                ∫ x, F x * φ x ∂domainMeasure D.carrier) → r = T F := by
  obtain ⟨V,hV,hKV,_hVc,hVR,I,hi,_hbound⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR
  let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
  refine ⟨V,hV,hKV,hVR,I,hi,T,?_⟩
  intro F hF
  have hFV : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → F x = 0 := by
    filter_upwards [hF] with x hx hxV
    exact hx (fun hxK => hxV (hKV hxK))
  have heq (φ : SmoothTest D.carrier) := window_source_equation_on_test
    D C hp hC γ a hγm hγnonneg hγC ha V hV I hi F hFV φ
  refine ⟨window_source_equation_global D C hp hC γ a hγm hγnonneg hγC ha V hV I F hFV,
    heq, fun r hr => ?_⟩
  apply form_element_unique_of_test_pairings D C hp hC γ a hγm hγnonneg hγC ha
  intro φ
  exact (hr φ).trans (heq φ).symm

include hc hN ham hγlo hγhi hahi haCont hΓ hΓne in
 theorem exists_boundaryJoined_source_solution
    (K : Set (Space (m + 1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ K → F x = 0) :
    ∃ r : (M).toSubmodule,
      (∀ φ : SmoothTest D.carrier, ⟪r,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
      (∀ s : (M).toSubmodule,
        (∀ φ : SmoothTest D.carrier, ⟪s,e φ⟫_ℝ = ∫ x, F x * φ x ∂domainMeasure D.carrier) → s = r) ∧
      ∀ L : Set (Space (m + 1)), IsCompact L → L ⊆ Rstar →
        ∃ W : Set (Space (m + 1)), ∃ hW : IsOpen W, L ⊆ W ∧ closure W ⊆ Rstar ∧
          ∃ J : (M).toSubmodule →L[ℝ] H¹(W),
            (∀ ψ : SmoothTest D.carrier, J (e ψ) = testRestriction D W hW ψ) ∧
            ∀ φ : SmoothTest D.carrier, tsupport (φ : Space (m + 1) → ℝ) ⊆ W →
              Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (J r) x),
                gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ) (domainMeasure D.carrier) ∧
              Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
              (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (J r) x),
                gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
                ∫ x, F x * φ x ∂domainMeasure D.carrier := by
  obtain ⟨V,hV,_hKV,_hVR,I,_hi,T,hT⟩ := exists_boundaryJoined_source_operator
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne K hK hKR
  obtain ⟨_hfull,heq,hunique⟩ := hT F hF
  refine ⟨T F,heq,hunique,?_⟩
  intro L hL hLR
  obtain ⟨W,hW,hLW,_hWc,hWR,J,hj,_hbound⟩ :=
    exists_boundaryJoined_representative D c C N hp hc hC hN γ a hγm ham
      hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne L hL hLR
  refine ⟨W,hW,hLW,hWR,J,hj,fun φ hs => ?_⟩
  exact source_equation_regular_test D C hp hC γ a hγm hγnonneg hγC ha W hW J hj F (T F) heq φ hs

end WeightedCalderon.SuperquadraticSource

end
