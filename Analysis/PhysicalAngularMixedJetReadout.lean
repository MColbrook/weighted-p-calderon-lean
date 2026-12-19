module
public import Proof.Manuscript.MovingTrace.ReorderedAngularMixedJets

/-! Ordinary angular mixed jets are restrictions of the SAME true full
frequency/tangential jet, including local open-face germs. This is the
unequal-space two-factor specialization of the attributed pinned
ReorderedAngularMixedJets argument, OpenAICalderon 606ebcb3, BSD-3-Clause,
Carstea/Oksanen. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPaper
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_angularMixedJet_le_swapped_joint
    {O : Set (E × P)} (hO : IsOpen O) {F : E × P → V}
    (hF : ContDiffOn ℝ ∞ F O) (p : P) (ξ : E) (hq : (ξ,p)∈O) (j l : ℕ) :
    ‖angularMixedJet j l (fun p ξ => F (ξ,p)) p ξ‖≤‖iteratedFDeriv ℝ (j+l) F (ξ,p)‖ := by
  obtain ⟨g,hg,_,U,hU,hqU,hUO,he⟩ :=
    exists_contDiff_extension_near_compact hO (isCompact_singleton (x := (ξ,p)))
      (singleton_subset_iff.mpr hq) hF
  let L : (P × E) →L[ℝ] (E × P) :=
    (ContinuousLinearMap.snd ℝ P E).prod (ContinuousLinearMap.fst ℝ P E)
  have hL (q : P × E) : L q=(q.2,q.1) := rfl
  have hLN : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one (by
    intro q
    rw [hL,one_mul,Prod.norm_def]
    exact max_le (norm_snd_le q) (norm_fst_le q))
  let f (p : P) (ν : E) := F (ν,p)
  let g' (p : P) (ν : E) := g (ν,p)
  have hEg : g=ᶠ[nhds (ξ,p)] F :=
    Filter.mem_of_superset (hU.mem_nhds (hqU (mem_singleton _))) he
  have hComp : Function.uncurry g'=ᶠ[nhds (p,ξ)] Function.uncurry f :=
    hEg.comp_tendsto L.continuous.continuousAt
  change ‖angularMixedJet j l f p ξ‖≤_
  rw [←angularMixedJet_congr_germ hComp j l,←(hEg.iteratedFDeriv ℝ (j+l)).eq_of_nhds]
  apply (norm_mixedSlice_iteratedFDeriv_le (hg.comp_continuousLinearMap (g := L)) p ξ j l).trans
  rw [L.iteratedFDeriv_comp_right hg (p,ξ) (by simp : ((j+l:ℕ):ℕ∞ω)≤∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_fin,hL]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLN)

end WeightedCalderon.GreenSource
