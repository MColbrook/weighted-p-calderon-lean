module
public import ActualFlatLinearBoundaryGradient
public import SourceExtension

/-! Construct actual nested chart cutoffs, an open plateau, a compact CONVEX
window and a positive closed-upper halfball from an actual open chart target
and a point in it. The outer cutoff is genuinely constant1 near every point
of the inner support. No buffer, cutoff, radius or halfwindow certificate is
an input. Codex AI; attributed actual compact cutoff,
Mathlib open-ball/compact/convex geometry reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric TopologicalSpace SobolevSpace
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_nested_chart_bootstrap_window
    {m : ℕ} (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : IsOpen O)
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0∈O) :
    ∃ (η χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
      (S K : Set (EuclideanSpace ℝ (Fin (m+1)))) (R : ℝ),
      tsupport η.toFun⊆O ∧ tsupport χ.toFun⊆O ∧
      (∀ y∈HalfSpace.upper (m+1),|η.toFun y|≤ 1) ∧
      (∀ y∈tsupport χ.toFun,η.toFun=ᶠ[𝓝 y]1) ∧
      IsOpen S ∧ (∀ y∈S,χ.toFun y=1) ∧
      IsCompact K ∧ Convex ℝ K ∧ K⊆S ∧ P0∈K ∧
      0< R ∧ nativeClosedUpperBall P0 (4*R)⊆K := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨s,hs,hBall⟩ := Metric.isOpen_iff.mp hO P0 hP0
  have hOuter : closedBall P0 (s/2)⊆O := by
    intro y hy
    apply hBall
    have hd : dist y P0≤ s/2 := hy
    change dist y P0< s
    linarith only [hd,hs]
  obtain ⟨η0,T,hη,hηc,hηO,hT,hOuterT,hTO,hηone,hηrange⟩ :=
    Extension.exists_cutoff_one_near_compact
      (closedBall P0 (s/2)) O (isCompact_closedBall _ _) hO hOuter
  let η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤ :=
    ⟨η0,hη,hηc,subset_univ _⟩
  have hInnerT : closedBall P0 (s/4)⊆T := by
    apply Subset.trans _ hOuterT
    apply closedBall_subset_closedBall
    linarith only [hs]
  obtain ⟨χ0,S,hχ,hχc,hχT,hS,hInnerS,hST,hχone,_⟩ :=
    Extension.exists_cutoff_one_near_compact
      (closedBall P0 (s/4)) T (isCompact_closedBall _ _) hT hInnerT
  let χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤ :=
    ⟨χ0,hχ,hχc,subset_univ _⟩
  refine ⟨η,χ,S,closedBall P0 (s/4),s/16,hηO,hχT.trans hTO,?_,?_,
    hS,hχone,isCompact_closedBall _ _,convex_closedBall _ _,hInnerS,?_,by positivity,?_⟩
  · intro y _
    rw [abs_of_nonneg (hηrange y).1]
    exact (hηrange y).2
  · intro y hy
    filter_upwards [hT.mem_nhds (hχT hy)] with z hz
    exact hηone hz
  · exact mem_closedBall_self (by positivity)
  · intro y hy
    have hyBall : y∈ball P0 (4*(s/16)) := hy.2
    have hradius : 4*(s/16)=s/4 := by ring
    rw [hradius] at hyBall
    exact ball_subset_closedBall hyBall

end WeightedCalderon.CriticalRegularity
