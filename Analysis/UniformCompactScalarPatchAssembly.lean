module
public import FinitePositiveHolderExponent
public import FiniteCoverScalarExtension
public import SourceExtension

/-! Uniform actual physical scalar patches on a compact set construct ONE
global compact scalar C1 function near that ENTIRE set, with an actual global
derivative Holder bound. A true compact thickening, finite subcover, positive
common exponent, actual exponent lowering and actual scalar partition assembly
are all constructed BEFORE every state. Matching is required only on the
actual closed source set, not outside it.
Codex AI; attributed Mathlib compactness/finite minima
and the separately reviewed genuine scalar finite-cover assembly are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_compact_scalar_extension_of_local_patches
    {n : ℕ} {T : Type*}
    (K S : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hS : IsClosed S)
    (u : T → EuclideanSpace ℝ (Fin n) → ℝ)
    (hLocal : ∀ P ∈ K,∃ (r : ℝ) (a C M N : ℝ≥0),
      0 < r ∧ 0 < a ∧ a < 1 ∧
      ∀ t : T,∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 f ∧ HolderOnWith C a (fderiv ℝ f) (closedBall P r) ∧
        (∀ x ∈ closedBall P r,‖f x‖ ≤ M) ∧
        (∀ x ∈ closedBall P r,‖fderiv ℝ f x‖ ≤ N) ∧
        EqOn f (u t) (S ∩ closedBall P r)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (a A D : ℝ≥0),
      IsOpen V ∧ K ⊆ V ∧ 0 < a ∧ a < 1 ∧
      ∀ t : T,∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
        HolderWith A a (fderiv ℝ F) ∧
        (∀ x,‖fderiv ℝ F x‖ ≤ D) ∧ EqOn F (u t) (S ∩ V) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hAt (P : K) := hLocal P P.property
  choose r a C M N hr ha ha1 hStates using hAt
  let r0 (P : K) := min (r P) 1
  have hr0 (P : K) : 0 < r0 P := lt_min (hr P) zero_lt_one
  have hr0r (P : K) : r0 P ≤ r P := min_le_left _ _
  have hr01 (P : K) : r0 P ≤ 1 := min_le_right _ _
  let U (P : K) : Set E := ball (P : E) (r0 P/4)
  have hU (P : K) : IsOpen (U P) := isOpen_ball
  have hUb (P : K) : Bornology.IsBounded (U P) := isBounded_ball
  have hConv (P : K) : Convex ℝ (U P) := convex_ball _ _
  have hURaw (P : K) : U P ⊆ closedBall (P : E) (r P) := by
    intro x hx
    have hd : dist x (P : E) < r0 P/4 := hx
    change dist x (P : E) ≤ r P
    have hh := hr0r P
    have hp := hr0 P
    linarith only [hd,hh,hp]
  have hDiameter (P : K) : ∀ x ∈ U P,∀ y ∈ U P,dist x y ≤ 1 := by
    intro x hx y hy
    have hxD : dist x (P : E) < r0 P/4 := hx
    have hyD0 : dist y (P : E) < r0 P/4 := hy
    have hyD : dist (P : E) y < r0 P/4 := by simpa only [dist_comm] using hyD0
    have hd := dist_triangle x (P : E) y
    have hp := hr01 P
    linarith only [hxD,hyD,hd,hp]
  have hCover : K ⊆ ⋃ P : K,U P := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (div_pos (hr0 ⟨x,hx⟩) (by norm_num))⟩
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK (isOpen_iUnion hU) hCover
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover U hU hLO
  have hCoverL : L ⊆ ⋃ i : s,U i.val := by
    intro x hx
    rcases mem_iUnion.mp (hs hx) with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨his,hxi⟩
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hxi⟩
  obtain ⟨b,hb,hb1,hba⟩ :=
    exists_actual_positive_finite_common_holder_exponent (fun i : s => a i.val)
      (fun i => ha i.val)
  have hCompactSL : IsCompact (S ∩ L) := hL.inter_left hS
  have hCoverSL : S ∩ L ⊆ ⋃ i : s,U i.val := inter_subset_right.trans hCoverL
  obtain ⟨A,D,hAssembly⟩ :=
    exists_uniform_finite_cover_scalar_C1_holder_extension (S ∩ L) hCompactSL
      (fun i : s => U i.val) (fun i => hU i.val) (fun i => hUb i.val)
      (fun i => hConv i.val) hCoverSL
      (fun i => M i.val) (fun i => N i.val) (fun i => C i.val) b hb1.le
  refine ⟨interior L,b,A,D,isOpen_interior,hKL,hb,hb1,?_⟩
  intro t
  have hEach (i : s) := hStates i.val t
  choose f hf hFH hM hN hEq using hEach
  have hLocalF (i : s) :
      ContDiffOn ℝ 1 (f i) (U i.val) ∧
      (∀ x ∈ U i.val,‖f i x‖ ≤ (M i.val : ℝ)) ∧
      (∀ x ∈ U i.val,‖fderiv ℝ (f i) x‖ ≤ (N i.val : ℝ)) ∧
      HolderOnWith (C i.val) b (fderiv ℝ (f i)) (U i.val) := by
    refine ⟨(hf i).contDiffOn,(fun x hx => hM i x (hURaw i.val hx)),
      (fun x hx => hN i x (hURaw i.val hx)),?_⟩
    exact actual_holderOn_decrease_exponent_of_diameter_le_one
      (U i.val) (fderiv ℝ (f i)) (C i.val) b (a i.val) (hba i)
      (hDiameter i.val) ((hFH i).mono (hURaw i.val))
  have hMatch (i : s) (x : E) (hx : x ∈ S ∩ L) (hxU : x ∈ U i.val) :
      f i x = u t x := hEq i ⟨hx.1,hURaw i.val hxU⟩
  obtain ⟨F,hFC,hFc,hFEq,hFD,hFH⟩ := hAssembly f (u t) hLocalF hMatch
  refine ⟨F,hFC,hFc,hFH,hFD,?_⟩
  intro x hx
  exact hFEq ⟨hx.1,interior_subset hx.2⟩

end WeightedCalderon.CriticalRegularity
