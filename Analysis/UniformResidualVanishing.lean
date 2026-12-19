module

public import UniformColumnShrinking
public import UniformPointTestInverse

/-! Shrinking actual operator tests eliminate the possible point residual.
The literal compact-test forcing and the actual unshifted inverse action,
not an assumed point-source identity, give the vanishing point values.
The displayed family features are explicit auxiliary hypotheses; their
concrete quadratic-bump construction is a separate theorem. This file
therefore does not by itself claim the complete Green delta laws.
Reuse/adaptation: the shrinking residual/DCT argument of NativeCapGreenKernel,
Cârstea/Oksanen, OpenAI Calderon 606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause. New proof: Codex AI. -/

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
local notation "point" => uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "column" => uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "forcing" => uniformTestForcing (Ω : Set (Space (m+1))) Ω.isOpen p γ a hγ ha
  (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx)))

 theorem uniformGreenColumn_eq_point_of_operator_tests
    (q : Space (m+1)) (hq : q ∈ Ω)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (Space (m+1))))
    (φ : ℕ → TestFunctionOn (m+1) (Ω : Set (Space (m+1))))
    (hφq : ∀ k, (φ k).1.toFun q = 0)
    (κ : ℝ) (hκ : κ ≠ 0)
    (hFq : ∀ k, forcing (φ k) q = κ)
    (hs : ∀ k, tsupport (forcing (φ k) : Space (m+1) → ℝ) ⊆ K)
    (B : ℝ) (hbound : ∀ k y, |forcing (φ k) y| ≤ B)
    (hzero : ∀ y ≠ q, ∀ᶠ k : ℕ in atTop, forcing (φ k) y = 0) :
    ∀ ψ : SmoothTest Ω, column q hq ψ = point q hq ψ := by
  obtain ⟨β,hβ,hβc,hβΩ,hβrange,hβone,hβsmall,hβzero⟩ :=
    exists_euclidean_pole_cutoffs (Ω : Set (Space (m+1))) Ω.isOpen q hq
  let η : SmoothTest Ω := ⟨β 0,hβ 0,hβc 0,hβΩ 0⟩
  have hηq : η q = 1 := by
    have h : {y : Space (m+1) | β 0 y = 1} ∈ 𝓝 q := hβone 0
    exact (mem_of_mem_nhds h : q ∈ {y : Space (m+1) | β 0 y = 1})
  let b := point q hq η - column q hq η
  have hr (ψ : SmoothTest Ω) : point q hq ψ - column q hq ψ = ψ q * b :=
    uniformSourcePointValue_residual_eq_mul_value (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi q hq η hηq ψ
  have hv (k : ℕ) : point q hq (forcing (φ k)) = 0 :=
    (uniformSourcePointValue_test_inverse (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi q hq (φ k)).trans (hφq k)
  have he (k : ℕ) : column q hq (forcing (φ k)) = -(κ*b) := by
    have h := hr (forcing (φ k))
    rw [hv,hFq] at h
    linarith
  have hT := uniformGreenColumnIntegral_tendsto_zero (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq K hK hKΩ (fun k => forcing (φ k)) hs B hbound hzero
  have hb : b = 0 := by
    have hc : Tendsto (fun k => column q hq (forcing (φ k))) atTop (𝓝 (-(κ*b))) :=
      tendsto_const_nhds.congr (fun k => (he k).symm)
    have hz : κ*b = 0 := neg_eq_zero.mp (tendsto_nhds_unique hc hT)
    exact (mul_eq_zero.mp hz).resolve_left hκ
  intro ψ
  have h := hr ψ
  rw [hb,mul_zero] at h
  exact (sub_eq_zero.mp h).symm

end WeightedCalderon.GreenSource
end
