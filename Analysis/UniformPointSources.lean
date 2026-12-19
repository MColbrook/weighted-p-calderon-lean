module

public import UniformLocalSourcePositive
public import UniformLocalSourceSmooth
public import PositiveRieszRows
public import CompactTestSources
public import PhysicalReadoutAlgebra

/-! Point evaluation of the actual unshifted DJ inverse on genuine
compact smooth sources is a linear functional. Smooth representatives
are constructed by the proved all-order interior regularity theorem;
none is a certificate premise. No point evaluation on all L2 sources
or L2 kernel row across a pole is asserted.
Reuse: the actual local source construction and regularity bridge by
Codex AI, Mathlib representative uniqueness.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "S" => uniformDJSourceH1 (n := m+1) (Ω : Set (Space (m+1)))
  (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformSmoothSource_exists (φ : SmoothTest Ω) :
    ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (Ω : Set (Space (m+1))) ∧
      v =ᵐ[domainMeasure Ω] (wkpBaseCoordinateCLM (S (compactTestSource Ω hΩb φ)) : Space (m+1) → ℝ) := by
  exact uniformDJSource_exists_smooth_representative (n := m+1) (Ω : Set (Space (m+1)))
    (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
    (compactTestSource Ω hΩb φ) φ φ.contDiff.contDiffOn (compactTestSource_ae Ω hΩb φ)

 def uniformSmoothSourceReading (φ : SmoothTest Ω) : Space (m+1) → ℝ :=
  (uniformSmoothSource_exists (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ).choose

 theorem uniformSmoothSourceReading_smooth (φ : SmoothTest Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (uniformSmoothSourceReading (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ)
      (Ω : Set (Space (m+1))) :=
  (uniformSmoothSource_exists (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ).choose_spec.1

 theorem uniformSmoothSourceReading_ae (φ : SmoothTest Ω) :
    uniformSmoothSourceReading (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ
      =ᵐ[domainMeasure Ω] (wkpBaseCoordinateCLM (S (compactTestSource Ω hΩb φ)) : Space (m+1) → ℝ) :=
  (uniformSmoothSource_exists (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ).choose_spec.2

local notation "reading" => uniformSmoothSourceReading (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "smooth" => uniformSmoothSourceReading_smooth (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "representative" => uniformSmoothSourceReading_ae (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 def uniformSourcePointValue (q : Space (m+1)) (hq : q ∈ Ω) : SmoothTest Ω →ₗ[ℝ] ℝ where
  toFun φ := reading φ q
  map_add' φ ψ := by
    have hsum : reading (φ+ψ) =ᵐ[domainMeasure Ω]
        (wkpBaseCoordinateCLM (S (compactTestSource Ω hΩb φ + compactTestSource Ω hΩb ψ)) : Space (m+1) → ℝ) := by
      simpa only [map_add] using representative (φ+ψ)
    exact source_continuous_readings_add (Ω : Set (Space (m+1))) Ω.isOpen S
      (compactTestSource Ω hΩb φ) (compactTestSource Ω hΩb ψ)
      (reading φ) (reading ψ) (reading (φ+ψ))
      (smooth φ).continuousOn (smooth ψ).continuousOn (smooth (φ+ψ)).continuousOn
      (representative φ) (representative ψ) hsum hq
  map_smul' t φ := by
    have hsmul : reading (t • φ) =ᵐ[domainMeasure Ω]
        (wkpBaseCoordinateCLM (S (t • compactTestSource Ω hΩb φ)) : Space (m+1) → ℝ) := by
      simpa only [map_smul] using representative (t • φ)
    exact source_continuous_readings_smul (Ω : Set (Space (m+1))) Ω.isOpen S t
      (compactTestSource Ω hΩb φ) (reading φ) (reading (t • φ))
      (smooth φ).continuousOn (smooth (t • φ)).continuousOn
      (representative φ) hsmul hq

 theorem uniformSourcePointValue_eq_reading (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : SmoothTest Ω) (v : Space (m+1) → ℝ) (hv : ContinuousOn v (Ω : Set (Space (m+1))))
    (hvrep : v =ᵐ[domainMeasure Ω]
      (wkpBaseCoordinateCLM (S (compactTestSource Ω hΩb φ)) : Space (m+1) → ℝ)) :
    uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ = v q := by
  exact Measure.eqOn_open_of_ae_eq ((representative φ).trans hvrep.symm) Ω.isOpen
    (smooth φ).continuousOn hv hq

 theorem uniformSourcePointValue_nonnegative (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : SmoothTest Ω) (hφ : ∀ x ∈ Ω, 0 ≤ φ x) :
    0 ≤ uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ := by
  have hF : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ compactTestSource Ω hΩb φ x := by
    filter_upwards [compactTestSource_ae Ω hΩb φ,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΩx
    rw [hx]
    exact hφ x hΩx
  have hpos := uniformDJSource_nonnegative (n := m+1) (Nat.succ_pos m)
    (Ω : Set (Space (m+1))) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
    (compactTestSource Ω hΩb φ) hF
  have hread : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ reading φ x := by
    filter_upwards [representative φ,hpos] with x hx hz
    rw [hx]
    exact hz
  exact continuous_nonnegative_of_ae (Ω : Set (Space (m+1))) Ω.isOpen (reading φ)
    (smooth φ).continuousOn hread q hq

 theorem uniformSourcePointValue_mono (q : Space (m+1)) (hq : q ∈ Ω)
    (φ ψ : SmoothTest Ω) (hφψ : ∀ x ∈ Ω, φ x ≤ ψ x) :
    uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ ≤
      uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq ψ := by
  have h := uniformSourcePointValue_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq (ψ-φ) (fun x hx => sub_nonneg.mpr (hφψ x hx))
  rw [map_sub] at h
  exact sub_nonneg.mp h

end WeightedCalderon.GreenSource
end
