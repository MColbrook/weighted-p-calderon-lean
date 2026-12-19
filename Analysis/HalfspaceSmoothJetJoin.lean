module
public import Proof.CalderonN.ClosedHalfSpaceExtension
public import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic
/-! Actual smooth gluing across a flat interface from equality of all native
one-sided Taylor jets. No ambient extension or glued-smoothness certificate
is assumed. The two halfspaces are closed, and the conclusion is ONE genuine
ambient C-infinity field. This is the metric/interface gluing step of
manuscript Theorem4.2, before its physical chart and compact-collar realization.
Reuse: the closed-cover Taylor-series argument of OpenAICalderon
ClosedHalfSpaceExtension (BSD-3-Clause) and Mathlib calculus (Apache-2.0).
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def upperJetHalfSpace (P : Type*) : Set (P × ℝ) := univ ×ˢ Ici 0

theorem uniqueDiffOn_upperJetHalfSpace :
    UniqueDiffOn ℝ (upperJetHalfSpace P) :=
  UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set P)) (uniqueDiffOn_Ici 0)

def smoothJetJoin (f g : P × ℝ → F) : P × ℝ → F := by
  classical
  exact (lowerHalfSpace P).piecewise f g

theorem smoothJetJoin_eq_lower (f g : P × ℝ → F) :
    EqOn (smoothJetJoin f g) f (lowerHalfSpace P) := by
  classical
  intro q hq
  exact Set.piecewise_eq_of_mem _ _ _ hq

theorem smoothJetJoin_eq_upper (f g : P × ℝ → F)
    (hzero : ∀ p : P, f (p,0)=g (p,0)) :
    EqOn (smoothJetJoin f g) g (upperJetHalfSpace P) := by
  classical
  intro q hq
  by_cases hs : q ∈ lowerHalfSpace P
  · have hz : q.2=0 := le_antisymm hs.2 hq.2
    rw [show q=(q.1,0) from Prod.ext rfl hz]
    exact (smoothJetJoin_eq_lower f g (by simp [lowerHalfSpace])).trans (hzero q.1)
  · exact Set.piecewise_eq_of_notMem _ _ _ hs

theorem contDiff_smoothJetJoin (f g : P × ℝ → F)
    (hf : ContDiffOn ℝ ∞ f (lowerHalfSpace P))
    (hg : ContDiffOn ℝ ∞ g (upperJetHalfSpace P))
    (hjets : ∀ (k : ℕ) (p : P),
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (p,0) =
        iteratedFDerivWithin ℝ k g (upperJetHalfSpace P) (p,0)) :
    ContDiff ℝ ∞ (smoothJetJoin f g) := by
  classical
  let S := lowerHalfSpace P
  let T := upperJetHalfSpace P
  let H := smoothJetJoin f g
  let J := S.piecewise (ftaylorSeriesWithin ℝ f S) (ftaylorSeriesWithin ℝ g T)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_lowerHalfSpace
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_upperJetHalfSpace
  have hSC : IsClosed S := isClosed_univ.prod isClosed_Iic
  have hTC : IsClosed T := isClosed_univ.prod isClosed_Ici
  have hCover : S ∪ T = univ := by
    ext q
    simp only [S,T,lowerHalfSpace,upperJetHalfSpace,mem_union,mem_prod,
      mem_univ,true_and,mem_Iic,mem_Ici,iff_true]
    exact le_total q.2 0
  have hzero (p : P) : f (p,0)=g (p,0) := by
    simpa only [iteratedFDerivWithin_zero_apply] using
      congrArg (fun m : (P × ℝ) [×0]→L[ℝ] F => m (fun _ => 0)) (hjets 0 p)
  have hJS : ∀ k, EqOn (fun q => J q k) (fun q => ftaylorSeriesWithin ℝ f S q k) S :=
    fun k q hq => by simp [J,Set.piecewise_eq_of_mem _ _ _ hq]
  have hJT : ∀ k, EqOn (fun q => J q k) (fun q => ftaylorSeriesWithin ℝ g T q k) T := by
    intro k q hq
    by_cases hs : q ∈ S
    · have hz : q.2=0 := le_antisymm hs.2 hq.2
      rw [show q=(q.1,0) from Prod.ext rfl hz]
      exact (hJS k (by simp [S,lowerHalfSpace])).trans (hjets k q.1)
    · simp [J,Set.piecewise_eq_of_notMem _ _ _ hs]
  have hHS : EqOn H f S := smoothJetJoin_eq_lower f g
  have hHT : EqOn H g T := smoothJetJoin_eq_upper f g hzero
  have hHJS : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) H J S :=
    ((hf.ftaylorSeriesWithin hS).congr hHS).congr_series (fun k _ => (hJS k).symm)
  have hHJT : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) H J T :=
    ((hg.ftaylorSeriesWithin hT).congr hHT).congr_series (fun k _ => (hJT k).symm)
  have hHJ : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) H J (S ∪ T) := by
    refine ⟨fun q hq => hq.elim (hHJS.zero_eq q) (hHJT.zero_eq q),
      fun k hk q hq => ?_,
      fun k hk => (hHJS.cont k hk).union_of_isClosed (hHJT.cont k hk) hSC hTC⟩
    by_cases hs : q ∈ S
    · by_cases ht : q ∈ T
      · exact (hHJS.fderivWithin k hk q hs).union (hHJT.fderivWithin k hk q ht)
      · exact (hHJS.fderivWithin k hk q hs).mono_of_mem_nhdsWithin (by
          filter_upwards [eventually_mem_nhdsWithin,
            nhdsWithin_le_nhds (hTC.isOpen_compl.mem_nhds ht)] with z hz hn
          exact hz.resolve_right hn)
    · have ht := hq.resolve_left hs
      exact (hHJT.fderivWithin k hk q ht).mono_of_mem_nhdsWithin (by
        filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (hSC.isOpen_compl.mem_nhds hs)] with z hz hn
        exact hz.resolve_left hn)
  rw [hCover] at hHJ
  exact contDiffOn_univ.mp hHJ.contDiffOn

end WeightedCalderon.InterfaceGluing
