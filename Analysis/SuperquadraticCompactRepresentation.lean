module

public import SuperquadraticCompactRectangles
public import SupportedWindowIdentity

/-! The actual patched superquadratic kernel represents every compact L2
source away from its support. One genuinely constructed rectangle contains
the entire compact support; actual extension/restriction, source uniqueness
and supported-integral identities identify its reading with ANY genuine
weighted form source solution. No pole-L2 row, global H1 representative,
Green law or kernel representation certificate is an input.
New proof: Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (c C N : ℝ)
    (hp : 2 < p) (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Γ : Set (Space (m+1))) (hΓ : Γ ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hΓne : ∀ b ∈ Γ, a b ≠ 0)
    (hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ (boundaryJoinedRegular D.carrier a Γ))
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a (boundaryJoinedRegular D.carrier a Γ))
local notation "Rstar" => boundaryJoinedRegular D.carrier a Γ
local notation "Rect" => KernelRectangle D C hp hC γ a hγm hγnonneg hγC ha Rstar

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "cover" => actualSuperquadraticGreenCover D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "Kern" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

 theorem actualSuperquadraticGreenKernel_represents_supported_rectangle
    (r : Rect) (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFU : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ r.U → F y = 0) :
    ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f r.V ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) r.V]
        (wkpBaseCoordinateCLM (r.J (windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha r.U r.I F)) : Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V, Integrable (fun y => Kern (x,y) * F y) (domainMeasure D.carrier) ∧
        (∫ y, Kern (x,y) * F y ∂domainMeasure D.carrier) = f x := by
  let FU := restrictDerivLp r.hUΩ F
  have hext := sourceExtension_restrict_of_support D.carrier r.U r.hU.measurableSet r.hUΩ F hFU
  obtain ⟨f,hf,hrep,hread⟩ := patchedKernel_source_representation D C hp hC γ a hγm hγnonneg hγC ha Rstar cover r FU
  rw [hext] at hrep
  refine ⟨f,hf,hrep,fun x hx => ?_⟩
  have heq : (fun y => Kern (x,y) * FU y) =ᵐ[SobolevSpace.domainMeasure (m+1) r.U]
      fun y => Kern (x,y) * F y := by
    filter_upwards [restrictDerivLp_apply_ae r.hUΩ F] with y hy
    rw [hy]
  have hzero : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ r.U → Kern (x,y) * F y = 0 := by
    filter_upwards [hFU] with y hy hyU
    rw [hy hyU,mul_zero]
  obtain ⟨hint,hintEq⟩ := supported_integral_from_window D.carrier r.U r.hU.measurableSet r.hUΩ
    (fun y => Kern (x,y) * F y) hzero ((hread x hx).1.congr heq)
  exact ⟨hint,hintEq.trans ((integral_congr_ae heq).symm.trans (hread x hx).2)⟩

 theorem actualSuperquadraticGreenKernel_represents_source_solution
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (z : (M).toSubmodule)
    (hsource : ∀ ψ : SmoothTest D.carrier, ⟪z,e ψ⟫_ℝ = ∫ y, F y * ψ y ∂domainMeasure D.carrier)
    (q : Space (m+1)) (hq : q ∈ Rstar) (hqK : q ∉ K) :
    ∃ r : Rect, K ⊆ r.U ∧ q ∈ r.V ∧
      ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f r.V ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) r.V] (wkpBaseCoordinateCLM (r.J z) : Space (m+1) → ℝ) ∧
        Integrable (fun y => Kern (q,y) * F y) (domainMeasure D.carrier) ∧
          (∫ y, Kern (q,y) * F y ∂domainMeasure D.carrier) = f q := by
  obtain ⟨r,hKU,hqV⟩ := exists_superquadratic_rectangle_for_compact_source D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR q hq hqK
  have hFU : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ r.U → F y = 0 := by
    filter_upwards [hF] with y hy hyU
    exact hy (fun hyK => hyU (hKU hyK))
  obtain ⟨f,hf,hrep,hread⟩ := actualSuperquadraticGreenKernel_represents_supported_rectangle D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR r F hFU
  have hsol : windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha r.U r.I F = z := by
    apply form_element_unique_of_test_pairings D C hp hC γ a hγm hγnonneg hγC ha
    intro ψ
    exact (window_source_equation_on_test D C hp hC γ a hγm hγnonneg hγC ha r.U r.hU r.I r.hi F hFU ψ).trans
      (hsource ψ).symm
  rw [hsol] at hrep
  exact ⟨r,hKU,hqV,f,hf,hrep,(hread q hqV).1,(hread q hqV).2⟩

end WeightedCalderon.SuperquadraticSource
end
