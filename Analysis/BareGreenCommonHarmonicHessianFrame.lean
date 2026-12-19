module

public import BareGreenPointPoleJets
public import FiniteGreenPoleRange
public import SourceChartSecondJetRange

/-! The finite paired harmonic Hessian frame in the ORIGINAL common harmonic
coordinates. Actual distinct poles in the prescribed matched open set and
the SAME finite real coefficients for both genuine Green kernels are constructed.
No source-potential smoothness, supplied Hessian frame, or chart certificate
is assumed. The first metric's displayed coordinates are genuinely harmonic.
Reuses the independently reviewed bare-Green compact-potential theorem and
finite-pole/jet arguments, attributed BSD-3-Clause OpenAICalderon source-jet
linear algebra, and Mathlib finite-dimensional basis selection.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_bareGreenGerm_common_harmonic_hessian_frame
    (hn : 2 ≤ m+1) {Ω W S : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    (hWΩ : W ⊆ Ω)
    {g₁ g₂ : CalderonN.MetricField (m+1)}
    (hg₁ : CalderonN.SmoothMetric Ω g₁) (hg₂ : CalderonN.SmoothMetric Ω g₂)
    (hCoord₁ : CalderonN.HarmonicCoordinates Ω g₁)
    {G₁ G₂ : Y × Y → ℝ}
    (hG₁ : CalderonN.GreenGerm Ω g₁ G₁) (hG₂ : CalderonN.GreenGerm Ω g₂ G₂)
    (hGreen : EqOn G₁ G₂ (CalderonN.OffDiagonal W))
    (hS : IsOpen S) (hSne : S.Nonempty) (hSW : S ⊆ W)
    (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S) :
    ∃ (k : ℕ) (a : Fin k → S) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ)) (U : Set Y),
      IsOpen U ∧ P ∈ U ∧ Function.Injective a ∧ U ⊆ Ω ∧
      (∀ x ∈ U,∀ i,x ≠ (a i : Y)) ∧
      (∀ i,CalderonN.Harmonic U g₁
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i))) ∧
      (∀ i,CalderonN.Harmonic U g₂
        (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i))) ∧
      (∀ i,EqOn
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i))
        (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) (W ∩ U)) ∧
      LinearIndependent ℝ (fun i => CalderonN.hessian
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) P) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian
          (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) P) ↔
          H.transpose = H ∧ ((g₁ P)⁻¹ * H).trace = 0) := by
  classical
  have hSΩ : S ⊆ Ω := hSW.trans hWΩ
  have hSmooth : ∀ (K : Compacts Y),(K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ),ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g₁ G₁) f) Ω :=
    fun K hK f => metric_compact_kernel_potential_smooth_of_bareGreenGerm
      hn hΩ hg₁ hG₁ K hK f
  obtain ⟨k,a,U,hU,hPU,hu₁,ha,hUΩ,hAvoid,hH₁,hRange⟩ :=
    exists_actual_finite_pole_family_with_full_secondJet_range
      hn hΩ hConn hg₁ hG₁ hS hSne hSΩ P hP hPS hSmooth
  let u₁ := finiteScalarFamily (fun i x => G₁ (x,(a i : Y)))
  let u₂ := finiteScalarFamily (fun i x => G₂ (x,(a i : Y)))
  have hH₂ : ∀ d : Fin k → ℝ,CalderonN.Harmonic U g₂ (u₂ d) :=
    finite_green_pole_family_harmonic hΩ hU hUΩ hg₂ hG₂
      (fun i => (a i : Y)) (fun i => hSΩ (a i).property) hAvoid
  have hCoordU : CalderonN.HarmonicCoordinates U g₁ :=
    fun i => ⟨(hCoord₁ i).1.mono hUΩ,fun x hx => (hCoord₁ i).2 x (hUΩ hx)⟩
  have hSpan := CalderonPatch.hessianSpan_of_harmonicJetRange
    hU hPU hCoordU u₁ hu₁ hRange
  obtain ⟨ℓ,b,hLI,hFinite⟩ :=
    exists_finite_hessian_basis_of_span g₁ (fun d => u₁ d) P hSpan
  have hEq (d : Fin k → ℝ) : EqOn (u₁ d) (u₂ d) (W ∩ U) := by
    intro x hx
    change (∑ i,d i*G₁ (x,(a i : Y))) = ∑ i,d i*G₂ (x,(a i : Y))
    apply Finset.sum_congr rfl
    intro i _
    rw [hGreen ⟨hx.1,hSW (a i).property,hAvoid x hx.2 i⟩]
  exact ⟨k,a,ℓ,b,U,hU,hPU,ha,hUΩ,hAvoid,
    fun i => hH₁ (b i),fun i => hH₂ (b i),fun i => hEq (b i),hLI,hFinite⟩

end WeightedCalderon.GreenSource
end
