module

public import SourceExtension
public import WeakProblem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Genuine smooth compact pole cutoffs on an open Euclidean domain,
with exact plateaus and supports shrinking through every neighborhood.
The explicit radii and shrinking-support argument adapt OpenAICalderon
GreenPoleNeighborhood, commit 606ebcb3305a1780744151f8455e6ab81243e8fc,
Cârstea/Oksanen, BSD-3-Clause; manifold chart assumptions are unnecessary
for this actual Euclidean construction. Mathlib supplies ContDiffBump.
New bridge: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
noncomputable section

namespace WeightedCalderon.GreenSource
open Filter Set Metric
open WeightedCalderon.WeakProblem
open scoped Topology

 theorem exists_euclidean_pole_cutoffs {n : ℕ}
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (q : Space n) (hq : q ∈ Ω) :
    ∃ χ : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k)) ∧
      (∀ k, HasCompactSupport (χ k)) ∧
      (∀ k, tsupport (χ k) ⊆ Ω) ∧
      (∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1) ∧
      (∀ k, χ k =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ U ∈ 𝓝 q, ∀ᶠ k : ℕ in atTop, tsupport (χ k) ⊆ U) ∧
      ∀ x ≠ q, ∀ᶠ k : ℕ in atTop, χ k x = 0 := by
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hq)
  let r (k : ℕ) : ℝ := R * (1 / ((k : ℝ)+1)) / 2
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrR (k : ℕ) : r k < R := by
    have hN : 1 ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have he' : 1 / ((k : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hN
    have he := mul_le_mul_of_nonneg_left he' hR.le
    dsimp only [r]
    linarith
  have hrad : Tendsto r atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := R)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 2
    simpa [r] using h
  let β (k : ℕ) : ContDiffBump q := ⟨r k/2,r k,by positivity,by linarith [hr k]⟩
  let χ (k : ℕ) := (β k : Space n → ℝ)
  have hs (U : Set (Space n)) (hU : U ∈ 𝓝 q) :
      ∀ᶠ k : ℕ in atTop, tsupport (χ k) ⊆ U := by
    obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [hrad.eventually (eventually_lt_nhds hs)] with k hk
    rw [(β k).tsupport_eq]
    exact (closedBall_subset_ball hk).trans hsub
  refine ⟨χ,fun k => (β k).contDiff,fun k => (β k).hasCompactSupport,?_,?_,?_,hs,?_⟩
  · intro k
    rw [(β k).tsupport_eq]
    exact (closedBall_subset_ball (hrR k)).trans hB
  · intro k x
    exact ⟨(β k).nonneg,(β k).le_one⟩
  · intro k
    filter_upwards [ball_mem_nhds q (β k).rIn_pos] with x hx
    exact (β k).one_of_mem_closedBall (ball_subset_closedBall hx)
  · intro x hx
    have hN : ({x} : Set (Space n))ᶜ ∈ 𝓝 q :=
      isClosed_singleton.isOpen_compl.mem_nhds (notMem_singleton_iff.mpr hx.symm)
    filter_upwards [hs ({x} : Set (Space n))ᶜ hN] with k hk
    exact image_eq_zero_of_notMem_tsupport (fun h => hk h (mem_singleton x))

end WeightedCalderon.GreenSource
end
