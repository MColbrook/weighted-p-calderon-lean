module

public import SuperquadraticSourceKernelIntegrability

/-! Actual kernel potentials for arbitrary compactly supported L2 sources.
Genuine joint source/test integrability and Fubini prove the exact
source-reading duality, real local L1 and actual row integrability AE
on EVERY compact regular subset. No smoothness of F, pole-L2 row or
pointwise representation at every rough-data pole is asserted. The
Bochner integral's exceptional values are immaterial to these proved AE
claims. Codex AI; includes dimension two. -/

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

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

local notation "hR" => boundaryJoinedRegular_isOpen D a haCont Γ
local notation "Ropen" => (⟨Rstar,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "hRΩ" => (boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left
local notation "reading" => actualCompactBoundaryReading D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "smooth" => actualCompactBoundaryReading_smooth D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "reciprocity" => actualCompactBoundaryReading_integral_reciprocity D c C N hp hc hC hN γ a
  hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 def actualSuperquadraticKernelSourcePotential
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) (x : Space (m+1)) : ℝ :=
  ∫ y, globalGreen (x,y) * F y ∂domainMeasure D.carrier

local notation "potential" => actualSuperquadraticKernelSourcePotential
  D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR

 theorem actualSuperquadraticKernelSourcePotential_test_pairing
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (φ : SmoothTest Ropen) :
    Integrable (fun x => φ x * potential F x) (domainMeasure D.carrier) ∧
      Integrable (fun y => F y * reading φ y) (domainMeasure D.carrier) ∧
      (∫ x, φ x * potential F x ∂domainMeasure D.carrier) =
        ∫ y, F y * reading φ y ∂domainMeasure D.carrier := by
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  have hij := actualSuperquadraticGreenKernel_source_test_integrable
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK φ
  have hleft (x : Space (m+1)) :
      (∫ y, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier) =
        φ x * potential F x := by
    change (∫ y, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier) =
      φ x * ∫ y, globalGreen (x,y) * F y ∂domainMeasure D.carrier
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hright : (fun y => ∫ x, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier)
      =ᵐ[domainMeasure D.carrier] fun y => F y * reading φ y := by
    filter_upwards [hFK] with y hy
    by_cases hyK : y ∈ K
    · have hfac : (∫ x, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier) =
          F y * ∫ x, globalGreen (y,x) * φ x ∂domainMeasure D.carrier := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        rw [actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a
          hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR x y]
        ring
      rw [hfac,(actualSuperquadraticGreenKernel_represents_compact_smooth_source
        D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        y (hKR hyK) φ).2]
    · simp only [hy hyK,mul_zero,integral_zero,zero_mul]
  refine ⟨hij.integral_prod_left.congr (Eventually.of_forall hleft),
    hij.integral_prod_right.congr hright,?_⟩
  calc
    _ = ∫ x, ∫ y, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier
        ∂domainMeasure D.carrier :=
      integral_congr_ae (Eventually.of_forall fun x => (hleft x).symm)
    _ = ∫ z, globalGreen z * (φ z.1 * F z.2)
        ∂(domainMeasure D.carrier).prod (domainMeasure D.carrier) :=
      (integral_prod _ hij).symm
    _ = ∫ y, ∫ x, globalGreen (x,y) * (φ x * F y) ∂domainMeasure D.carrier
        ∂domainMeasure D.carrier := integral_prod_symm _ hij
    _ = ∫ y, F y * reading φ y ∂domainMeasure D.carrier := integral_congr_ae hright

 theorem actualSuperquadraticKernelSourcePotential_locallyIntegrable
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    LocallyIntegrableOn (potential F) Rstar := by
  have hReg : IsOpen Rstar := boundaryJoinedRegular_isOpen D a haCont Γ
  apply (locallyIntegrableOn_iff hReg.isLocallyClosed).mpr
  intro L hLR hL
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hLV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact L Rstar hL hReg hLR
  let φ : SmoothTest Ropen := ⟨χ,hχ,hχc,hχR⟩
  have ht := (actualSuperquadraticKernelSourcePotential_test_pairing
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK φ).1
  have hμ : (domainMeasure D.carrier).restrict L = (volume : Measure (Space (m+1))).restrict L := by
    rw [domainMeasure,Measure.restrict_restrict hL.measurableSet,
      inter_eq_left.mpr (hLR.trans hRΩ)]
  have hh := ht.restrict (s := L)
  rw [hμ] at hh
  apply hh.congr
  filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
  change χ x * potential F x = potential F x
  rw [hχone (hLV hx),one_mul]

 theorem actualSuperquadraticGreenKernel_source_rows_integrable_on_compact_ae
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (L : Set (Space (m+1))) (hL : IsCompact L) (hLR : L ⊆ Rstar) :
    ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict L,
      Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier) := by
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hLV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact L Rstar hL hR hLR
  let φ : SmoothTest Ropen := ⟨χ,hχ,hχc,hχR⟩
  have hij := actualSuperquadraticGreenKernel_source_test_integrable
    D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    K hK hKR F hFK φ
  have hμ : (domainMeasure D.carrier).restrict L = (volume : Measure (Space (m+1))).restrict L := by
    rw [domainMeasure,Measure.restrict_restrict hL.measurableSet,
      inter_eq_left.mpr (hLR.trans hRΩ)]
  have hh := ae_restrict_of_ae (s := L) hij.prod_right_ae
  rw [hμ] at hh
  filter_upwards [hh,ae_restrict_mem hL.measurableSet] with x hx hxL
  have hχx : φ x = 1 := hχone (hLV hxL)
  simpa only [hχx,one_mul] using hx

end WeightedCalderon.SuperquadraticSource
end
