module
public import LocalC1HolderScalarExtension
public import UniformCompactScalarPatchAssembly
public import HolderScalarAnchorBounds

/-! Genuine entire CLOSED-domain scalar assembly. Actual local interior C1/Holder
scalars and ONE true scalar boundary collar matching the SAME interior function
construct ONE compact global C1 scalar, with actual global Frechet-derivative
Holder and exact matching on every point of the closed domain. A real finite
cover, common positive exponent, cutoff scalar products and scalar partition
assembly are constructed. No vector-jet extension or supplied partition is used.
Codex AI; attributed actual supported products and finite scalar assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_whole_closed_domain_scalar_C1_holder_extension
    {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hΩBounded : Bornology.IsBounded Ω)
    (v f0 F : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V)
    (hFrontier : frontier Ω ⊆ V)
    (a A B : ℝ≥0) (ha : 0 < a) (ha1 : a < 1)
    (hF : ContDiff ℝ 1 F) (hFH : HolderWith A a (fderiv ℝ F))
    (hFB : ∀ x,‖fderiv ℝ F x‖ ≤ B)
    (hFv : EqOn F v (Ω ∩ V)) (hF0 : EqOn F f0 (frontier Ω))
    (hInterior : ∀ P ∈ Ω,∃ (r : ℝ) (C b : ℝ≥0),
      0 < r ∧ closedBall P r ⊆ Ω ∧ 0 < b ∧ b < 1 ∧
      ContDiffOn ℝ 1 v (ball P r) ∧ HolderOnWith C b (fderiv ℝ v) (ball P r)) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (b C D : ℝ≥0),
      0 < b ∧ b < 1 ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      HolderWith C b (fderiv ℝ g) ∧ (∀ x,‖fderiv ℝ g x‖ ≤ D) ∧
      EqOn g v Ω ∧ EqOn g f0 (frontier Ω) := by
  classical
  let w := fun x => if x ∈ Ω then v x else f0 x
  have hLocal : ∀ P ∈ closure Ω,∃ (r : ℝ) (b C M N : ℝ≥0),
      0 < r ∧ 0 < b ∧ b < 1 ∧ ∀ _t : Unit,
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 f ∧ HolderOnWith C b (fderiv ℝ f) (closedBall P r) ∧
        (∀ x ∈ closedBall P r,‖f x‖ ≤ M) ∧
        (∀ x ∈ closedBall P r,‖fderiv ℝ f x‖ ≤ N) ∧
        EqOn f w (closure Ω ∩ closedBall P r) := by
    intro P hP
    by_cases hPΩ : P ∈ Ω
    · obtain ⟨r,C,b,hr,hBall,hb,hb1,hv,hH⟩ := hInterior P hPΩ
      obtain ⟨f,Ai,Mi,Ni,hf,hfc,hfH,hfD,hfM,hfv⟩ :=
        exists_actual_local_C1_holder_scalar_extension v P r hr hv C b hb1.le hH
      refine ⟨r/4,b,Ai,Mi,Ni,by positivity,hb,hb1,?_⟩
      intro _t
      refine ⟨f,hf,hfH.holderOnWith _,hfM,(fun x _ => hfD x),?_⟩
      intro x hx
      have hxΩ : x ∈ Ω := hBall
        (closedBall_subset_closedBall (by linarith only [hr]) hx.2)
      exact (hfv hx.2).trans (by simp only [w,if_pos hxΩ])
    · have hPF : P ∈ frontier Ω := by
        refine ⟨hP,?_⟩
        simpa only [hΩ.interior_eq] using hPΩ
      obtain ⟨r0,hr0,hBallV⟩ := Metric.isOpen_iff.mp hV P (hFrontier hPF)
      let r := r0/2
      have hr : 0 < r := by dsimp [r]; positivity
      have hClosedV : closedBall P r ⊆ V := by
        intro x hx
        apply hBallV
        have hd : dist x P ≤ r := hx
        change dist x P < r0
        dsimp [r] at hd
        linarith only [hd,hr0]
      let M0 : ℝ≥0 := ⟨‖F P‖,norm_nonneg _⟩
      let M : ℝ≥0 := ⟨(M0 : ℝ)+((B : ℝ)+(A : ℝ)*r^(a : ℝ))*r,by positivity⟩
      have hM : ∀ x ∈ closedBall P r,‖F x‖ ≤ M :=
        (actual_C1_holder_anchor_ball_bounds F hF P r hr.le M0 B A a
          le_rfl (hFB P) hFH).2
      refine ⟨r,a,A,M,B,hr,ha,ha1,?_⟩
      intro _t
      refine ⟨F,hF,hFH.holderOnWith _,hM,(fun x _ => hFB x),?_⟩
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · exact (hFv ⟨hxΩ,hClosedV hx.2⟩).trans (by simp only [w,if_pos hxΩ])
      · have hxF : x ∈ frontier Ω := by
          refine ⟨hx.1,?_⟩
          simpa only [hΩ.interior_eq] using hxΩ
        exact (hF0 hxF).trans (by simp only [w,if_neg hxΩ])
  obtain ⟨O,b,C,D,hO,hCover,hb,hb1,hAssembly⟩ :=
    exists_uniform_actual_compact_scalar_extension_of_local_patches
      (closure Ω) (closure Ω) hΩBounded.isCompact_closure isClosed_closure
      (fun _ : Unit => w) hLocal
  obtain ⟨g,hg,hgc,hgH,hgD,hEq⟩ := hAssembly ()
  refine ⟨g,b,C,D,hb,hb1,hg,hgc,hgH,hgD,?_,?_⟩
  · intro x hx
    exact (hEq ⟨subset_closure hx,hCover (subset_closure hx)⟩).trans
      (by simp only [w,if_pos hx])
  · intro x hx
    have hxΩ : x ∉ Ω := by
      simpa only [hΩ.interior_eq] using hx.2
    exact (hEq ⟨frontier_subset_closure hx,hCover (frontier_subset_closure hx)⟩).trans
      (by simp only [w,if_neg hxΩ])

end WeightedCalderon.CriticalRegularity
