module
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import LocalMixedJointJetReconstruction
public import Proof.CalderonN.TaylorJetCalculus

/-! Full TRUE joint jets on the closure from actual mixed jets. The norm
estimate is proved on the open interior by genuine local smooth germs and
passes to the closure by continuity of the actual within Taylor jets.
No globally joint smooth extension or quantitative extension norm is assumed.
Codex AI; Mathlib within-jet continuity and attributed
pinned TaylorJetCalculus plus the proved 2^k product reconstruction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem norm_closed_product_joint_jet_le_mixed
    {Ω : Set E} (hΩ : IsOpen Ω) (hUnique : UniqueDiffOn ℝ (closure Ω))
    (f : P × E → ℝ)
    (hf : ContDiffOn ℝ ∞ f ((univ : Set P) ×ˢ closure Ω))
    (p : P) (k : ℕ) {M : ℝ} (hM : 0≤M)
    (hMixed : ∀ x∈closure Ω,∀ j≤k,∀ l≤k,
      ‖iteratedFDeriv ℝ j (fun s : P => iteratedFDeriv ℝ l (fun y => f (s,y)) x) p‖≤M) :
    ∀ x∈closure Ω,
      ‖iteratedFDerivWithin ℝ k f ((univ : Set P) ×ˢ closure Ω) (p,x)‖≤(2:ℝ)^k*M := by
  let S := (univ : Set P) ×ˢ closure Ω
  let U := (univ : Set P) ×ˢ Ω
  have hSU : U⊆S := fun _ h => ⟨h.1,subset_closure h.2⟩
  have hU : IsOpen U := isOpen_univ.prod hΩ
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hUnique
  have hfU : ContDiffOn ℝ ∞ f U := hf.mono hSU
  have hOpenBound (x : E) (hx : x∈Ω) :
      ‖iteratedFDerivWithin ℝ k f S (p,x)‖≤(2:ℝ)^k*M := by
    have hpx : (p,x)∈U := ⟨mem_univ _,hx⟩
    have hAt : ContDiffAt ℝ (k : ℕ∞ω) f (p,x) :=
      (hfU.contDiffAt (hU.mem_nhds hpx)).of_le (by simp)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD hAt (hSU hpx)]
    exact norm_joint_jet_le_two_pow_mul_mixed_of_open hU f hfU p x hpx k hM
      (hMixed x (subset_closure hx))
  have hCont : ContinuousOn
      (fun x : E => ‖iteratedFDerivWithin ℝ k f S (p,x)‖) (closure Ω) :=
    ((contDiffOn_iteratedFDerivWithin_top hf hUD k).continuousOn.norm).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨mem_univ _,hx⟩)
  intro x hx
  haveI : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht := ((hCont x hx).mono subset_closure).tendsto
  exact le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin hOpenBound)

end WeightedCalderon.DistributionRegularity
