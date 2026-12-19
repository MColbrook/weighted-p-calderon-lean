module

public import FinitePoleLinearFamily
public import NativeGreenHarmonicKernel

/-! Actual finite linear families of a genuine smooth off-diagonal harmonic kernel are harmonic on every open set avoiding their literal poles. New AI adapter Codex AI reuses root FiniteGreenPoleRange proof, with root authorship disclosed; no column L1/GreenGerm used. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m k : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem offDiagonal_finite_green_pole_family_harmonic
    {Ω U : Set Y} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : OffDiagonalHarmonicKernel Ω g G)
    (a : Fin k → Y) (ha : ∀ i,a i ∈ Ω)
    (hAvoid : ∀ x ∈ U,∀ i,x ≠ a i) (c : Fin k → ℝ) :
    CalderonN.Harmonic U g (finiteScalarFamily (fun i x => G (x,a i)) c) := by
  apply finiteScalarFamily_harmonic hU g
  intro i
  have hs : U ⊆ Ω \ {a i} :=
    fun x hx => ⟨hUΩ hx,fun he => hAvoid x hx i (mem_singleton_iff.mp he)⟩
  have h := hG.harmonic_left hΩ hg (ha i)
  exact ⟨h.1.mono hs,fun x hx => h.2 x (hs hx)⟩


end WeightedCalderon.GreenSource
end
