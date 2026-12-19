module

public import SuperquadraticGreenCorrectionReading
public import LocalGreenParametrixTesting

/-! Genuine annular parametrix pairing for the actual superquadratic
inverse kernel. Both source readings use the same constructed compact-index
Riesz operator. Literal classical DJ equations, true weighted reciprocity,
and off-support kernel representation yield the pairing. The test support
avoids the pole; integrability through the pole is not presumed.
New proof: Codex AI; canonical readings and source
reciprocity by Codex AI. Includes dimension two. -/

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
 theorem actualSuperquadraticGreenKernel_parametrix_pairing
    (hQB : Q ⊆ B) (q : Space (m+1)) (hq : q ∈ Q) (F : SmoothTest W)
    (hFsupp : tsupport (F : Space (m+1) → ℝ) ⊆ Q) (hqF : q ∉ tsupport (F : Space (m+1) → ℝ)) :
    Integrable (fun x => globalGreen (q,x) * F x) (domainMeasure D.carrier) ∧
    Integrable (fun x => localGreen (q,x) * F x) (domainMeasure D.carrier) ∧
    Integrable (fun x => greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x)
      (domainMeasure D.carrier) ∧
    (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) =
      (∫ x, localGreen (q,x) * F x ∂domainMeasure D.carrier) -
      ∫ x, greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x ∂domainMeasure D.carrier := by
  let K := tsupport (χ : Space (m+1) → ℝ)
  have hK : IsCompact K := χ.hasCompactSupport
  have hKR : K ⊆ Rstar := χ.tsupport_subset.trans hWR
  have hFK : tsupport (F : Space (m+1) → ℝ) ⊆ K := by
    intro x hx
    apply subset_tsupport (χ : Space (m+1) → ℝ)
    change χ x ≠ 0
    rw [hχone x (hQB (hFsupp hx))]
    exact one_ne_zero
  let E := annularSource q hq
  have hEK : tsupport (E : Space (m+1) → ℝ) ⊆ K := (annularSupport q hq).trans sdiff_subset
  let u := reading K hK hKR (embed F) hFK
  let v := reading K hK hKR (embed E) hEK
  have hu := actualBoundarySmoothReading_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (embed F) hFK
  have hPDE := actualBoundarySmoothReading_classical_source D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (embed F) hFK
  have hraw := uniformGreenKernel_annular_parametrix_testing W hWb p c C δW N hp1 hc hC hδW hN γ a
    hγW haW hloW hhiW haloW hahiW q (hQW hq) χ F (hχone q (hQB hq))
    (fun x hx => hχone x (hQB (hFsupp (subset_tsupport _ hx)))) B U hB hU hχone htrans hUW
    (fun x hx => hUQ.ne_of_mem hx hq) u (hu.mono hWR)
    (fun x hx => hPDE x (hWR (χ.tsupport_subset hx)))
  have herror (x : Space (m+1)) :
      linearizedCutoffRemainder p γ a χ (fun z => localGreen (q,z)) x = E x :=
    (uniformGreenAnnularSource_apply_row W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW
      χ B U Q hB hU hQ hχone htrans hUW hQW hUQ q hq x).symm
  simp_rw [herror] at hraw
  have hrecip := actualBoundarySmoothReading_integral_reciprocity D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
    hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (embed F) (embed E) hFK hEK
  change Integrable (fun x => u x * E x) (domainMeasure D.carrier) ∧
    Integrable (fun x => F x * v x) (domainMeasure D.carrier) ∧
    (∫ x, u x * E x ∂domainMeasure D.carrier) = ∫ x, F x * v x ∂domainMeasure D.carrier at hrecip
  have hGrep := actualSuperquadraticGreenKernel_smooth_reading_off_support D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR (embed F) hFK
    (tsupport (F : Space (m+1) → ℝ)) F.hasCompactSupport (F.tsupport_subset.trans hWR)
    Subset.rfl q (hWR (hQW hq)) hqF
  have hEconvert := LinearizedLocal.integral_domain_eq_window (D.carrier : Set (Space (m+1))) W W.isOpen.measurableSet hWΩ
    (fun x => u x * E x) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (E.tsupport_subset hs)),mul_zero])
  have hFconvert := LinearizedLocal.integral_domain_eq_window (D.carrier : Set (Space (m+1))) W W.isOpen.measurableSet hWΩ
    (fun x => localGreen (q,x) * F x) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (F.tsupport_subset hs)),mul_zero])
  have hILW := (uniformGreenKernel_smooth_source_representation W hWb p c C δW N hp1 hc hC hδW hN γ a
    hγW haW hloW hhiW haloW hahiW q (hQW hq) F).1
  have hIL : Integrable (fun x => localGreen (q,x) * F x) (domainMeasure D.carrier) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right (f := fun x => localGreen (q,x)) (g := (F : Space (m+1) → ℝ))).trans
        ((subset_tsupport _).trans F.tsupport_subset))).mp
    simpa only [IntegrableOn,domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict W.isOpen.measurableSet,
      inter_eq_left.mpr hWΩ] using hILW
  have heq : (fun x => F x * v x) =ᵐ[domainMeasure D.carrier]
      (fun x => greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x) := by
    apply Eventually.of_forall
    intro x
    change F x * v x = greenCutoffCorrection p γ a χ globalGreen localGreen transition x q * F x
    by_cases hx : x ∈ Q
    · have h := actualSuperquadraticGreenCorrection_eq_source_reading D c C N hp hc hC hN γ a
        hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR
        W hWR δW hδW haloW χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
        K hK hKR sdiff_subset x q hx hq
      change greenCutoffCorrection p γ a χ globalGreen localGreen transition x q = v x at h
      rw [h]
      ring
    · have hz : F x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hFsupp hs))
      rw [hz,zero_mul,mul_zero]
  change (∫ x, u x * E x ∂domainMeasure D.carrier) = ∫ x, u x * E x ∂domainMeasure W at hEconvert
  change (∫ x, localGreen (q,x) * F x ∂domainMeasure D.carrier) =
    ∫ x, localGreen (q,x) * F x ∂domainMeasure W at hFconvert
  have hidentity := hraw.2
  rw [← hFconvert,← hEconvert,hrecip.2.2,integral_congr_ae heq] at hidentity
  refine ⟨hGrep.1,hIL,hrecip.2.1.congr heq,?_⟩
  have hGvalue := hGrep.2
  change (∫ x, globalGreen (q,x) * F x ∂domainMeasure D.carrier) = u q at hGvalue
  linarith only [hidentity,hGvalue]

end WeightedCalderon.SuperquadraticSource
end
