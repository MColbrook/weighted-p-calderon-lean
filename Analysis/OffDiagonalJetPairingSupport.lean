module

public import OffDiagonalJetPairing

/-! Off-pole pairing on the ORIGINAL fixed source space. The pole need only lie
outside the ACTUAL source support; it may lie inside the ambient compact K.
The smaller carrier is constructed as the genuine tsupport, and the two actual
kernel potentials agree because both are the same whole-space integral.
No changed source function, assumed carrier restriction or pairing certificate.
Adaptation: Codex AI from LocalGreenJetPairingSupport by Codex AI; reuses actual local jet/integral proofs
and pinned Mathlib fixed-support/compact-potential support identities. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open CalderonN (X MetricField SmoothMetric)
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "Y" => X (m+1)
variable {Ω : Set (X (m+1))} (hΩ : IsOpen Ω) {g : MetricField (m+1)}
    (hg : SmoothMetric Ω g)
    {G : X (m+1) × X (m+1) → ℝ} (hG : OffDiagonalHarmonicKernel Ω g G)

 theorem offDiagonal_jetFunctional_integral_of_pole_not_support
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (z : Y) (hz : z ∈ Ω) (f : 𝓓_{K}(Y,ℝ))
    (hzf : z ∉ tsupport (f : Y → ℝ))
    (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ) :
    let P := compactKernelPotential K (metricVolumeTransposeKernel g G) f
    ∃ V : Set Y, ∃ hV : IsOpen V, ∃ hzV : z ∈ V, V ⊆ Ω ∧
      ∃ hP : ContDiffOn ℝ ∞ P V,
        Integrable (fun x => (CalderonN.chartVolume g x * f x) *
          offDiagonalParameterJet hΩ hg hG z hz D x) ∧
        D (CalderonPatch.smoothSecondJet hV hzV P hP) =
          ∫ x, (CalderonN.chartVolume g x * f x) *
            offDiagonalParameterJet hΩ hg hG z hz D x := by
  let Kf : Compacts Y := ⟨tsupport (f : Y → ℝ),f.compact_supp⟩
  let ff : 𝓓_{Kf}(Y,ℝ) :=
    ⟨f,f.contDiff,fun x hx ↦ image_eq_zero_of_notMem_tsupport hx⟩
  have hKfΩ : (Kf : Set Y) ⊆ Ω := f.tsupport_subset.trans hKΩ
  have hP : compactKernelPotential Kf (metricVolumeTransposeKernel g G) ff =
      compactKernelPotential K (metricVolumeTransposeKernel g G) f := by
    funext y
    rw [compact_kernel_potential_eq_integral,compact_kernel_potential_eq_integral]
    rfl
  have h := offDiagonal_jetFunctional_integral_off_pole
    hΩ hg hG Kf hKfΩ z hz hzf ff D
  simpa only [hP, show (ff : Y → ℝ) = f from rfl] using h

end WeightedCalderon.GreenSource
end
