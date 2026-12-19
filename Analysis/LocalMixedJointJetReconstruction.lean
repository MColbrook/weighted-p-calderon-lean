module
public import MixedJointJetReconstruction
public import Proof.CalderonN.LocalMixedParameterJetCalculus

/-! Actual mixed parameter/spatial jets depend only on the joint open germ.
A genuine local smooth germ therefore transfers the 2^k full-jet estimate
without any global extension bound. Codex AI;
Mathlib neighbourhood products and actual derivative-germ congruence,
plus the attributed pinned compact smooth-germ factory, reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_parameter_spatial_jets_eq_of_joint_germ
    {f g : P × E → ℝ} {p : P} {x : E} (he : f=ᶠ[nhds (p,x)]g) (j l : ℕ) :
    iteratedFDeriv ℝ j (fun s : P => iteratedFDeriv ℝ l (fun y => f (s,y)) x) p=
      iteratedFDeriv ℝ j (fun s : P => iteratedFDeriv ℝ l (fun y => g (s,y)) x) p := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  have hJets : (fun s : P => iteratedFDeriv ℝ l (fun y => f (s,y)) x)
      =ᶠ[nhds p](fun s : P => iteratedFDeriv ℝ l (fun y => g (s,y)) x) := by
    filter_upwards [hU] with s hs
    have hSlice : (fun y => f (s,y))=ᶠ[nhds x](fun y => g (s,y)) :=
      Filter.mem_of_superset hV (fun y hy => hUV ⟨hs,hy⟩)
    exact (hSlice.iteratedFDeriv ℝ l).eq_of_nhds
  exact (hJets.iteratedFDeriv ℝ j).eq_of_nhds

theorem norm_joint_jet_le_two_pow_mul_mixed_of_open
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {U : Set (P × E)} (hU : IsOpen U)
    (f : P × E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (p : P) (x : E) (hpx : (p,x)∈U)
    (k : ℕ) {M : ℝ} (hM : 0≤M)
    (hMixed : ∀ j≤k,∀ l≤k,
      ‖iteratedFDeriv ℝ j (fun s : P => iteratedFDeriv ℝ l (fun y => f (s,y)) x) p‖≤M) :
    ‖iteratedFDeriv ℝ k f (p,x)‖≤(2:ℝ)^k*M := by
  obtain ⟨G,hG,he⟩ := exists_global_smooth_germ_of_open f hU hf hpx
  have hBound := norm_joint_jet_le_two_pow_mul_mixed G hG p x k hM
    (fun j hj l hl => by
      rw [mixed_parameter_spatial_jets_eq_of_joint_germ he j l]
      exact hMixed j hj l hl)
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds] at hBound
  exact hBound

end WeightedCalderon.DistributionRegularity
