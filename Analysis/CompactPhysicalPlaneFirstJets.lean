module
public import LinearPlaneFirstJets
public import CompactPhysicalResidualJets

/-! Uniform polynomial first spatial jets for an ACTUAL compact physical
plane family. The amplitude and the true total coordinate readout are fixed;
all constants precede the frequency. This is used for H1 Fourier integrability.
Codex AI; actual compact Faa di Bruno/bilinear estimates
and the attributed plane-wave jet theorem are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN WeightedCalderon.DistributionRegularity
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem exists_compact_physical_plane_first_jet_bound
    {J : Set E} (hJ : IsCompact J)
    (b : E → ℂ) (hb : ContDiff ℝ ∞ b)
    (r : E → F) (hr : ContDiff ℝ ∞ r) :
    ∃ C : ℝ,0≤C ∧ ∀ ξ : F,∀ x∈J,∀ j≤1,
      ‖iteratedFDeriv ℝ j (fun z => b z*Complex.exp (Complex.I*(⟪ξ,r z⟫_ℝ : ℂ))) x‖≤C*(1+‖ξ‖) := by
  obtain ⟨A,hA,hRead⟩ := exists_compact_weighted_local_pullback_jet_budget
    isOpen_univ isOpen_univ hJ (subset_univ _) r hr.contDiffOn (mapsTo_univ _ _) b hb.contDiffOn 1
  obtain ⟨B,hB,hPlane⟩ := linearPlaneWave_first_jet_bound (E := F)
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro ξ x hx j hj
  exact hRead (fun z : F => Complex.exp (Complex.I*(⟪ξ,z⟫_ℝ : ℂ)))
    (((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff)).cexp).contDiffOn
      B (1+‖ξ‖) hB (by positivity) (fun z hz i hi => hPlane ξ (r z) i hi) x hx j hj

end WeightedCalderon.GreenSource
