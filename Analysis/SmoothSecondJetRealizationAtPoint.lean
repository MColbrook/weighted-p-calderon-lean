module

public import CompactKernelJetComposition

/-! Every actual scalar second jet is realized by a global smooth function
at any displayed point. A genuine unit-ball compact test realizes the jet
at zero, and actual translation moves it to the point. No realization
certificate is assumed. Reuses pinned BSD-3-Clause OpenAICalderon
surjective_compactSecondJet and actual smooth jet translation.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem exists_global_smooth_secondJet_at_point
    {U : Set Y} (hU : IsOpen U) {x : Y} (hx : x ∈ U)
    (v : CalderonPatch.ScalarSecondJet (m+1)) :
    ∃ (q : Y → ℝ) (hq : ContDiff ℝ ∞ q),
      CalderonPatch.smoothSecondJet hU hx q hq.contDiffOn = v := by
  let K : Compacts Y := ⟨closedBall 0 1,isCompact_closedBall _ _⟩
  have hK : (K : Set Y) ∈ 𝓝 (0 : Y) := closedBall_mem_nhds _ (by norm_num)
  obtain ⟨f,hf⟩ := CalderonPatch.surjective_compactSecondJet hK v
  let q : Y → ℝ := fun y => f (y-x)
  have hq : ContDiff ℝ ∞ q := f.contDiff.comp (contDiff_id.sub contDiff_const)
  have ht := CalderonPatch.smoothSecondJet_translate isOpen_univ
    (mem_univ x) hq.contDiffOn
  have he : (fun y => q (x+y)) =ᶠ[𝓝 (0 : Y)] (f : Y → ℝ) :=
    Filter.Eventually.of_forall (fun y => by
      change f (x+y-x) = f y
      congr 1
      abel)
  refine ⟨q,hq,?_⟩
  calc
    _ = CalderonPatch.smoothSecondJet isOpen_univ (mem_univ x) q hq.contDiffOn :=
      CalderonPatch.smoothSecondJet_congr_germ hU isOpen_univ hx (mem_univ x)
        hq.contDiffOn hq.contDiffOn Filter.EventuallyEq.rfl
    _ = _ := ht.symm
    _ = CalderonPatch.compactSecondJet f := by
      unfold CalderonPatch.compactSecondJet
      apply CalderonPatch.smoothSecondJet_congr_germ
      exact he
    _ = v := hf

end WeightedCalderon.GreenSource
end
