module

public import SuperquadraticGreenCandidate
public import UniformGreenAnnularSources
public import GreenAnnularCorrectionSmooth
public import RegularTestSources

/-! A true smooth two-variable annular correction for the actual global
superquadratic kernel and actual local uniform Dirichlet inverse kernel.
The forcing is a genuine physical L2 compact source with one fixed transition
support. Smoothness across the inner diagonal follows from separated
actual kernels and compact parameter integration; no pole L2 assertion,
L2-valued source-family derivative or smooth inverse certificate is used.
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

include hB hU hQ htrans hUW hQW hUQ in
 theorem actualSuperquadraticGreenCorrection_joint_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space (m+1) × Space (m+1) =>
        greenCutoffCorrection p γ a χ globalGreen localGreen transition z.1 z.2) (Q ×ˢ Q) := by
  have hglob : ContDiffOn ℝ (⊤ : ℕ∞) globalGreen (Q ×ˢ U) :=
    (actualSuperquadraticGreenKernel_smooth D c C N hp hc hC hN γ a hγm ham hγnonneg hγC ha
      hγlo hγhi hahi haCont Γ hΓ hΓne hγR haR).mono
      (fun z hz => ⟨hWR (hQW hz.1),hWR (hUW hz.2),hUQ.symm.ne_of_mem hz.1 hz.2⟩)
  exact greenCutoffCorrection_joint_contDiffOn U Q Q transition hU hQ hQ (χ.hasCompactSupport.diff hB) htrans
    p γ a ((hγW).mono hUW) ((haW).mono hUW)
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδW (haloW x (hUW hx)))) χ χ.contDiff.contDiffOn
    globalGreen localGreen hglob
    (uniformGreenKernel_contDiffOn_separated W hWb p c C δW N hp1 hc hC hδW hN γ a hγW haW hloW hhiW haloW hahiW
      U Q hUW hQW hUQ)

end WeightedCalderon.SuperquadraticSource
end
