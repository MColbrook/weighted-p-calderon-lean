module

public import SuperquadraticGreenParametrixPairing
public import ContinuousTestSeparation

/-! Actual smooth comparison through the diagonal of the global
superquadratic weighted inverse kernel and the constructed local uniform
Dirichlet inverse kernel. Genuine annular source reciprocity and compact
test separation identify the off-diagonal difference with one jointly
smooth correction, including on the inner diagonal. Total kernel values
assigned on the diagonal are not asserted to be smooth.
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

local notation "globalGreen" => actualSuperquadraticGreenKernel D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
open WeightedCalderon.GreenSource

variable (W : TopologicalSpace.Opens (Space (m+1))) (hWR : (W : Set (Space (m+1))) ⊆ boundaryJoinedRegular D.carrier a Γ)
    (δW : ℝ) (hδW : 0 < δW) (haloW : ∀ x ∈ W, δW ≤ ‖a x‖)
local notation "hWΩ" => hWR.trans ((boundaryJoinedRegular_subset_regular D.carrier a Γ).trans inter_subset_left)
local notation "hWb" => D.bounded.subset hWΩ
local notation "hp1" => (lt_trans (show (1 : ℝ) < 2 from one_lt_two) hp)
local notation "hγW" => hγR.mono hWR
local notation "haW" => haR.mono hWR
local notation "hloW" => (fun x hx => hγlo x (hWΩ hx))
local notation "hhiW" => (fun x hx => hγhi x (hWΩ hx))
local notation "hahiW" => (fun x hx => hahi x (hWΩ hx))
local notation "localGreen" => uniformGreenKernel (m := m) W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW

variable (χ : SmoothTest W) (B U Q : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U) (hQ : IsOpen Q)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUW : U ⊆ (W : Set (Space (m+1)))) (hQW : Q ⊆ (W : Set (Space (m+1)))) (hUQ : Disjoint U Q)
local notation "annularSource" => uniformGreenAnnularSource W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW
  χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
local notation "transition" => tsupport (χ : Space (m+1) → ℝ) \ B

local notation "Ropen" => (⟨Rstar,boundaryJoinedRegular_isOpen D a haCont Γ⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "embed" => openTestInclusion Ropen W hWR
local notation "reading" => actualBoundarySmoothReading D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
  hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
local notation "annularSupport" => uniformGreenAnnularSource_tsupport_subset W hWb p c C δW N hp1 hc hC hδW hN γ a
  hγW haW hloW hhiW haloW hahiW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ

include hB hU hQ hχone htrans hUW hQW hUQ in
 theorem actualSuperquadraticGreenKernel_eq_local_sub_correction
    (hQB : Q ⊆ B) (x y : Space (m+1)) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) :
    globalGreen (x,y) = localGreen (x,y) - greenCutoffCorrection p γ a χ globalGreen localGreen transition x y := by
  let O := Q \ {y}
  have hO : IsOpen O := hQ.sdiff isClosed_singleton
  have hOQ : O ⊆ Q := sdiff_subset
  have hOΩ : O ⊆ (D.carrier : Set (Space (m+1))) := hOQ.trans (hQW.trans hWΩ)
  have hglobal : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => globalGreen (y,z)) O :=
    (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨hWR (hQW hy),hWR (hQW hz.1),(by simpa only [mem_singleton_iff] using hz.2 : z ≠ y).symm⟩)
  have hlocal : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => localGreen (y,z)) O :=
    (uniformGreenKernel_smooth W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨hQW hy,hQW hz.1,(by simpa only [mem_singleton_iff] using hz.2 : z ≠ y).symm⟩)
  have hcorr : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => greenCutoffCorrection p γ a χ globalGreen localGreen transition z y) Q :=
    (actualSuperquadraticGreenCorrection_joint_contDiffOn D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      W hWR δW hδW haloW χ B U Q hB hU hQ htrans hUW hQW hUQ).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,hy⟩)
  have heq : EqOn (fun z => globalGreen (y,z))
      (fun z => localGreen (y,z) - greenCutoffCorrection p γ a χ globalGreen localGreen transition z y) O := by
    apply continuous_eq_of_compact_test_pairings D.carrier O hO hOΩ _ _ hglobal.continuousOn
      (hlocal.continuousOn.sub (hcorr.continuousOn.mono hOQ))
    intro φ
    let F : SmoothTest W := openTestInclusion W (⟨O,hO⟩ : TopologicalSpace.Opens (Space (m+1))) (hOQ.trans hQW) φ
    have hFsupp : tsupport (F : Space (m+1) → ℝ) ⊆ Q := φ.tsupport_subset.trans hOQ
    have hpair := actualSuperquadraticGreenKernel_parametrix_pairing D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      W hWR δW hδW haloW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
      hQB y hy F hFsupp (fun h => (φ.tsupport_subset h).2 (by simp))
    calc
      (∫ z, globalGreen (y,z) * φ z ∂domainMeasure D.carrier) =
          (∫ z, localGreen (y,z) * F z ∂domainMeasure D.carrier) -
          ∫ z, greenCutoffCorrection p γ a χ globalGreen localGreen transition z y * F z ∂domainMeasure D.carrier :=
        hpair.2.2.2
      _ = ∫ z, (localGreen (y,z) - greenCutoffCorrection p γ a χ globalGreen localGreen transition z y) * φ z
          ∂domainMeasure D.carrier := by
        simp only [sub_mul]
        exact (integral_sub hpair.2.1 hpair.2.2.1).symm
  have h := heq (show x ∈ O from ⟨hx,by simpa only [mem_singleton_iff] using hxy⟩)
  change globalGreen (y,x) = localGreen (y,x) - greenCutoffCorrection p γ a χ globalGreen localGreen transition x y at h
  rw [actualSuperquadraticGreenKernel_symmetric D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR y x,
    uniformGreenKernel_symmetric W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW y x] at h
  exact h

include hB hU hQ hχone htrans hUW hQW hUQ in
 theorem actualSuperquadraticGreenKernel_difference_has_smooth_extension (hQB : Q ⊆ B) :
    ∃ H : Space (m+1) × Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H (Q ×ˢ Q) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → globalGreen (x,y) - localGreen (x,y) = H (x,y) := by
  refine ⟨(fun z => -greenCutoffCorrection p γ a χ globalGreen localGreen transition z.1 z.2),
    (actualSuperquadraticGreenCorrection_joint_contDiffOn D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
      W hWR δW hδW haloW χ B U Q hB hU hQ htrans hUW hQW hUQ).neg,?_⟩
  intro x hx y hy hxy
  have h := actualSuperquadraticGreenKernel_eq_local_sub_correction D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
    W hWR δW hδW haloW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ hQB x y hx hy hxy
  linarith only [h]

end WeightedCalderon.SuperquadraticSource
end
