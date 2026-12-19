module
public import SmoothingMixedDecay
public import Proof.Manuscript.MovingTrace.ClassicalAngularAnnulus

/-! Actual ordinary angular jets are additive, and the full cutoff
remainder of a classical symbol is genuinely smooth at the zero covector.
These facts are used for the same-symbol smoothing perturbation.
Codex AI; pinned angular calculus and Mathlib compact smooth extensions reused. -/
@[expose] public noncomputable section
namespace CalderonPaper
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem angularMixedJet_add_of_joint_smooth
    (f g : P × E → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j l : ℕ) (p : P) (ξ : E) :
    angularMixedJet j l (fun p ξ => f (p,ξ)+g (p,ξ)) p ξ =
      angularMixedJet j l (fun p ξ => f (p,ξ)) p ξ +
        angularMixedJet j l (fun p ξ => g (p,ξ)) p ξ := by
  have he : (fun p : P => iteratedFDeriv ℝ l
      (fun ξ : E => f (p,ξ)+g (p,ξ)) ξ) =
      (fun p : P => iteratedFDeriv ℝ l (fun ξ : E => f (p,ξ)) ξ) +
        (fun p : P => iteratedFDeriv ℝ l (fun ξ : E => g (p,ξ)) ξ) := by
    funext p
    exact fun_iteratedFDeriv_add_apply
      ((hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp))
      ((hg.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp))
  dsimp only [angularMixedJet]
  rw [he]
  exact fun_iteratedFDeriv_add_apply
    (((contDiff_iteratedFDeriv_slice_right hf l).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp))
    (((contDiff_iteratedFDeriv_slice_right hg l).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp))

theorem norm_angularMixedJet_add_local
    {U : Set P} (hU : IsOpen U) (f g : P × E → ℂ)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) (hg : ContDiff ℝ ∞ g)
    (j l : ℕ) (p : P) (hp : p ∈ U) (ξ : E) :
    ‖angularMixedJet j l (fun p ξ => f (p,ξ)+g (p,ξ)) p ξ‖ ≤
      ‖angularMixedJet j l (fun p ξ => f (p,ξ)) p ξ‖ +
        ‖angularMixedJet j l (fun p ξ => g (p,ξ)) p ξ‖ := by
  obtain ⟨F,hF,_,O,hO,hpO,hOU,hEq⟩ :=
    exists_contDiff_extension_near_compact (hU.prod isOpen_univ)
      (isCompact_singleton (x := (p,ξ)))
      (singleton_subset_iff.mpr (show (p,ξ) ∈ U ×ˢ (univ : Set E) from
        ⟨hp,mem_univ ξ⟩)) hf
  have hGerm : F =ᶠ[𝓝 (p,ξ)] f :=
    Filter.mem_of_superset (hO.mem_nhds (hpO (mem_singleton _))) hEq
  have hSum : (fun q => F q+g q) =ᶠ[𝓝 (p,ξ)] (fun q => f q+g q) :=
    hGerm.add (Filter.EventuallyEq.refl _ _)
  rw [←angularMixedJet_congr_germ
      (f := fun p ξ => F (p,ξ)+g (p,ξ))
      (g := fun p ξ => f (p,ξ)+g (p,ξ)) hSum j l,
    angularMixedJet_add_of_joint_smooth F g hF hg,
    angularMixedJet_congr_germ
      (f := fun p ξ => F (p,ξ)) (g := fun p ξ => f (p,ξ)) hGerm j l]
  exact norm_add_le _ _

theorem classical_cutoff_remainder_smooth
    {U J : Set P} {order : ℤ} {s : P → E → ℂ}
    (hU : IsOpen U) (H : CompactClassicalAngularSymbol U J order s) (N : ℕ) :
    ContDiffOn ℝ ∞ (fun q : P × E =>
      s q.1 q.2-H.cutoff q.2 • ∑ k ∈ Finset.range N, H.coefficient k q.1 q.2)
      (U ×ˢ univ) := by
  intro q hq
  have hs := H.smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  apply ContDiffAt.contDiffWithinAt
  by_cases hz : q.2 = 0
  · apply hs.congr_of_eventuallyEq
    have hnear : ∀ᶠ z : P × E in 𝓝 q, ‖z.2‖ < 1 :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (by simpa only [Function.comp_def,hz,norm_zero] using (show (0:ℝ) < 1 by norm_num)))
    filter_upwards [hnear] with z hz
    change s z.1 z.2-H.cutoff z.2 • _=s z.1 z.2
    rw [H.cutoffZero _ hz.le,zero_smul,sub_zero]
  · have hc : ContDiffAt ℝ ∞
        (fun z : P × E => ∑ k ∈ Finset.range N, H.coefficient k z.1 z.2) q :=
      ContDiffAt.sum (fun k _ =>
        (H.coefficientSmooth k).contDiffAt
          ((hU.prod isOpen_compl_singleton).mem_nhds ⟨hq.1,hz⟩))
    exact hs.sub
      ((H.cutoffSmooth.contDiffAt.comp q contDiffAt_snd).smul hc)

end CalderonPaper
