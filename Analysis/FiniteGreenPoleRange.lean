module

public import FinitePoleLinearFamily

/-! A true finite family of literal Green columns, with arbitrary finite
real coefficients, realizes the full harmonic second-jet space at P.
The finitely many actual pole points and a genuine open observation region
avoiding them are constructed. All family functions are genuinely smooth and
harmonic there; the range is derived from the actual point-pole span.
Reuse: actual finite-pole jet theorem and pinned open-chart jet linearity.
Author: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m k : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem finite_green_pole_family_harmonic
    {Ω U : Set Y} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (a : Fin k → Y) (ha : ∀ i,a i ∈ Ω)
    (hAvoid : ∀ x ∈ U,∀ i,x ≠ a i) (c : Fin k → ℝ) :
    CalderonN.Harmonic U g (finiteScalarFamily (fun i x => G (x,a i)) c) := by
  apply finiteScalarFamily_harmonic hU g
  intro i
  have hs : U ⊆ Ω \ {a i} :=
    fun x hx => ⟨hUΩ hx,fun he => hAvoid x hx i (mem_singleton_iff.mp he)⟩
  have h := hG.harmonic_left hΩ hg (ha i)
  exact ⟨h.1.mono hs,fun x hx => h.2 x (hs hx)⟩

theorem exists_actual_finite_pole_family_with_full_secondJet_range
    (hn : 2 ≤ m+1) {Ω S : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S)
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω) :
    ∃ (k : ℕ) (a : Fin k → S) (U : Set Y) (hU : IsOpen U) (hPU : P ∈ U)
      (hu : ∀ c : Fin k → ℝ,ContDiffOn ℝ ∞
        (finiteScalarFamily (fun i x => G (x,(a i : Y))) c) U),
      Function.Injective a ∧ U ⊆ Ω ∧
      (∀ x ∈ U,∀ i,x ≠ (a i : Y)) ∧
      (∀ c : Fin k → ℝ,CalderonN.Harmonic U g
        (finiteScalarFamily (fun i x => G (x,(a i : Y))) c)) ∧
      (CalderonPatch.sourceSecondJet hU hPU
        (finiteScalarFamily (fun i x => G (x,(a i : Y)))) hu).range =
          (CalderonPatch.laplaceOnSecondJet g P).ker := by
  classical
  obtain ⟨k,a,ha,hLI,hSpan⟩ :=
    exists_finite_actual_open_pointPole_secondJet_basis
      hn hΩ hConn hg hG hS hSne hSΩ P hP hPS hSmooth
  let poles : Fin k → Y := fun i => a i
  let U := Ω \ range poles
  have hU : IsOpen U := hΩ.sdiff (finite_range poles).isClosed
  have hPU : P ∈ U := by
    refine ⟨hP,?_⟩
    rintro ⟨i,hi⟩
    exact hPS (hi ▸ (a i).property)
  have hUΩ : U ⊆ Ω := sdiff_subset
  have hAvoid : ∀ x ∈ U,∀ i,x ≠ poles i := by
    intro x hx i he
    exact hx.2 ⟨i,he.symm⟩
  let f : Fin k → Y → ℝ := fun i x => G (x,poles i)
  have hH : ∀ c : Fin k → ℝ,CalderonN.Harmonic U g (finiteScalarFamily f c) :=
    finite_green_pole_family_harmonic hΩ hU hUΩ hg hG poles
      (fun i => hSΩ (a i).property) hAvoid
  have hf : ∀ i,ContDiffOn ℝ ∞ (f i) U := by
    intro i
    have hs : U ⊆ Ω \ {poles i} :=
      fun x hx => ⟨hUΩ hx,fun he => hAvoid x hx i (mem_singleton_iff.mp he)⟩
    exact (hG.harmonic_left hΩ hg (hSΩ (a i).property)).1.mono hs
  let hu := finiteScalarFamily_contDiffOn f hf
  refine ⟨k,a,U,hU,hPU,hu,ha,hUΩ,hAvoid,hH,?_⟩
  rw [sourceSecondJet_finiteScalarFamily_range hU hPU f hf]
  have hJet (i : Fin k) :
      CalderonPatch.smoothSecondJet hU hPU (f i) (hf i) =
        openPoleSecondJet hΩ hg hG hSΩ P hP hPS (a i) := by
    apply CalderonPatch.smoothSecondJet_congr_germ
    exact Filter.EventuallyEq.rfl
  simpa only [hJet] using hSpan

end WeightedCalderon.GreenSource
end
