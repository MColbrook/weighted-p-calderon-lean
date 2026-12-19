module

public import SuperquadraticGreenCorrectionSmooth
public import SuperquadraticSmoothRepresentation
public import UniformGreenAnnularSources
public import GreenAnnularCorrectionSmooth
public import RegularTestSources

/-! The explicit smooth annular correction equals the actual canonical
superquadratic inverse applied to the genuine compact annular forcing.
The canonical compact index may include observation points; the smaller
true forcing support is used in the proved off-support representation.
The kernel integral and source reading are constructed, not hypotheses.
New proof: Codex AI; actual source reading by
Codex AI. Includes dimension two. -/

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

 theorem actualSuperquadraticGreenCorrection_eq_source_reading
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ Rstar) (hEK : transition ⊆ K)
    (x y : Space (m+1)) (hx : x ∈ Q) (hy : y ∈ Q) :
    greenCutoffCorrection p γ a χ globalGreen localGreen transition x y =
      reading K hK hKR (embed (annularSource y hy)) ((annularSupport y hy).trans hEK) x := by
  have hsupport := annularSupport y hy
  have hKΩ : transition ⊆ (D.carrier : Set (Space (m+1))) := htrans.trans (hUW.trans hWΩ)
  have hconvert := LinearizedLocal.integral_domain_eq_window (D.carrier : Set (Space (m+1))) transition
    (χ.hasCompactSupport.diff hB).measurableSet hKΩ (fun z => globalGreen (x,z) * annularSource y hy z)
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hsupport hs)),mul_zero])
  have hxC : x ∉ transition := fun hxC => hUQ.ne_of_mem (htrans hxC) hx rfl
  have hrep := actualSuperquadraticGreenKernel_smooth_reading_off_support D c C N hp hc hC hN γ a
    hγm ham hγnonneg hγC ha hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR K hK hKR
    (embed (annularSource y hy)) (hsupport.trans hEK) transition (χ.hasCompactSupport.diff hB)
    (htrans.trans (hUW.trans hWR)) hsupport x (hWR (hQW hx)) hxC
  change (∫ z in transition, globalGreen (x,z) * annularSource y hy z) = _
  exact hconvert.symm.trans hrep.2

end WeightedCalderon.SuperquadraticSource
end
