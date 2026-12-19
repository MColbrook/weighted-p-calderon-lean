module

public import BareGreenCompactPotentials
public import OpenPoleSecondJetSpan

/-! The manuscript's local Green-pole jet lemma with no smooth-potential premise.
A bare genuine local GreenGerm supplies the actual smooth source potentials,
including in dimension two. Literal pole columns span exactly the harmonic
second-jet space, every value/first jet is unrestricted, and finitely many
DISTINCT actual poles in the prescribed open set suffice.
Reuse: the actual kernel-checked point-pole algebra and the actual
bare-Green compact-potential theorem by Codex AI, with
pinned BSD-3-Clause OpenAICalderon/Apache-2.0 PDEAtlas/Mathlib attribution
retained. New source-statement assembly: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem bareGreenGerm_local_pole_jet_lemma
    (hn : 2 ≤ m+1) {Ω S : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S) :
    Submodule.span ℝ (range (openPoleSecondJet hΩ hg hG hSΩ P hP hPS)) =
      (CalderonPatch.laplaceOnSecondJet g P).ker ∧
    (∀ (c : ℝ) (b : Fin (m+1) → ℝ),
      ∃ v ∈ Submodule.span ℝ (range (openPoleSecondJet hΩ hg hG hSΩ P hP hPS)),
        v.1 = c ∧ v.2.1 = b) ∧
    ∃ (k : ℕ) (a : Fin k → S),Function.Injective a ∧
      LinearIndependent ℝ (fun i => openPoleSecondJet hΩ hg hG hSΩ P hP hPS (a i)) ∧
      Submodule.span ℝ (range fun i => openPoleSecondJet hΩ hg hG hSΩ P hP hPS (a i)) =
        (CalderonPatch.laplaceOnSecondJet g P).ker := by
  have hSmooth : ∀ (K : Compacts Y),(K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ),ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω :=
    fun K hK f => metric_compact_kernel_potential_smooth_of_bareGreenGerm
      hn hΩ hg hG K hK f
  refine ⟨?_,?_,?_⟩
  · exact open_pointPole_secondJet_span_eq_harmonic_kernel
      hn hΩ hConn hg hG hS hSne hSΩ P hP hPS hSmooth
  · exact open_pointPole_value_and_first_jets_unrestricted
      hn hΩ hConn hg hG hS hSne hSΩ P hP hPS hSmooth
  · exact exists_finite_actual_open_pointPole_secondJet_basis
      hn hΩ hConn hg hG hS hSne hSΩ P hP hPS hSmooth

end WeightedCalderon.GreenSource
end
