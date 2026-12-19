module
public import UniformLocalC1HolderScalarExtension
public import UniformCompactScalarPatchAssembly
public import HolderScalarAnchorBounds

/-! Uniform family version of ClosedDomainScalarAssembly. A real finite scalar
partition is fixed before every state. Interior anchor/actual-derivative Holder
budgets and the SAME true scalar collar construct ONE compact global scalar for
each state, with common exponent and actual derivative bounds. No jet extension
or supplied partition. Codex AI; attributed existing
local supported-product and finite scalar assembly proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_whole_closed_domain_scalar_C1_holder_extension
    {n : ℕ} {T : Type*} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hΩBounded : Bornology.IsBounded Ω)
    (v F : T → EuclideanSpace ℝ (Fin n) → ℝ)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V)
    (hFrontier : frontier Ω ⊆ V)
    (a A B : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (hF : ∀ t,ContDiff ℝ 1 (F t))
    (hFH : ∀ t,HolderWith A a (fderiv ℝ (F t)))
    (hFB : ∀ t x,‖fderiv ℝ (F t) x‖≤B)
    (hFv : ∀ t,EqOn (F t) (v t) (Ω∩V))
    (hF0 : ∀ t,EqOn (F t) f0 (frontier Ω))
    (hInterior : ∀ P∈Ω,∃ (r : ℝ) (C b M N : ℝ≥0),
      0<r ∧ closedBall P r⊆Ω ∧ 0<b ∧ b<1 ∧
      ∀ t,ContDiffOn ℝ 1 (v t) (ball P r) ∧
        HolderOnWith C b (fderiv ℝ (v t)) (ball P r) ∧
        ‖v t P‖≤M ∧ ‖fderiv ℝ (v t) P‖≤N) :
    ∃ (b C D : ℝ≥0),0<b ∧ b<1 ∧
      ∀ t,∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ HolderWith C b (fderiv ℝ g) ∧
        (∀ x,‖fderiv ℝ g x‖≤D) ∧ EqOn g (v t) Ω ∧ EqOn g f0 (frontier Ω) := by
  classical
  let w := fun (t : T) x => if x∈Ω then v t x else f0 x
  have hLocal : ∀ P∈closure Ω,∃ (r : ℝ) (b C M N : ℝ≥0),
      0<r ∧ 0<b ∧ b<1 ∧ ∀ t,
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 f ∧ HolderOnWith C b (fderiv ℝ f) (closedBall P r) ∧
        (∀ x∈closedBall P r,‖f x‖≤M) ∧
        (∀ x∈closedBall P r,‖fderiv ℝ f x‖≤N) ∧
        EqOn f (w t) (closure Ω∩closedBall P r) := by
    intro P hP
    by_cases hPΩ : P∈Ω
    · obtain ⟨r,C,b,M,N,hr,hBall,hb,hb1,hAll⟩ := hInterior P hPΩ
      obtain ⟨Ai,Mi,Ni,hExt⟩ :=
        exists_uniform_actual_local_C1_holder_scalar_extension P r hr M N C b hb1.le
      refine ⟨r/4,b,Ai,Mi,Ni,by positivity,hb,hb1,?_⟩
      intro t
      obtain ⟨f,hf,hfc,hfH,hfD,hfM,hfv⟩ :=
        hExt (v t) (hAll t).1 (hAll t).2.1 (hAll t).2.2.1 (hAll t).2.2.2
      refine ⟨f,hf,hfH.holderOnWith _,hfM,(fun x _ => hfD x),?_⟩
      intro x hx
      have hxΩ : x∈Ω := hBall
        (closedBall_subset_closedBall (by linarith only [hr]) hx.2)
      exact (hfv hx.2).trans (by simp only [w,if_pos hxΩ])
    · have hPF : P∈frontier Ω := by
        refine ⟨hP,?_⟩
        simpa only [hΩ.interior_eq] using hPΩ
      obtain ⟨r0,hr0,hBallV⟩ := Metric.isOpen_iff.mp hV P (hFrontier hPF)
      let r := r0/2
      have hr : 0<r := by dsimp only [r];positivity
      have hClosedV : closedBall P r⊆V := by
        intro x hx
        apply hBallV
        have hd : dist x P≤r := hx
        change dist x P<r0
        dsimp only [r] at hd
        linarith only [hd,hr0]
      let M0 : ℝ≥0 := ‖f0 P‖₊
      let M : ℝ≥0 := ⟨(M0 : ℝ)+((B : ℝ)+(A : ℝ)*r^(a : ℝ))*r,by positivity⟩
      refine ⟨r,a,A,M,B,hr,ha,ha1,?_⟩
      intro t
      have hAnchor : ‖F t P‖≤M0 := by rw [hF0 t hPF];rfl
      have hM : ∀ x∈closedBall P r,‖F t x‖≤M :=
        (actual_C1_holder_anchor_ball_bounds (F t) (hF t) P r hr.le M0 B A a
          hAnchor (hFB t P) (hFH t)).2
      refine ⟨F t,hF t,(hFH t).holderOnWith _,hM,(fun x _ => hFB t x),?_⟩
      intro x hx
      by_cases hxΩ : x∈Ω
      · exact (hFv t ⟨hxΩ,hClosedV hx.2⟩).trans (by simp only [w,if_pos hxΩ])
      · have hxF : x∈frontier Ω := by
          refine ⟨hx.1,?_⟩
          simpa only [hΩ.interior_eq] using hxΩ
        exact (hF0 t hxF).trans (by simp only [w,if_neg hxΩ])
  obtain ⟨O,b,C,D,hO,hCover,hb,hb1,hAssembly⟩ :=
    exists_uniform_actual_compact_scalar_extension_of_local_patches
      (closure Ω) (closure Ω) hΩBounded.isCompact_closure isClosed_closure w hLocal
  refine ⟨b,C,D,hb,hb1,?_⟩
  intro t
  obtain ⟨g,hg,hgc,hgH,hgD,hEq⟩ := hAssembly t
  refine ⟨g,hg,hgc,hgH,hgD,?_,?_⟩
  · intro x hx
    exact (hEq ⟨subset_closure hx,hCover (subset_closure hx)⟩).trans
      (by simp only [w,if_pos hx])
  · intro x hx
    have hxΩ : x∉Ω := by simpa only [hΩ.interior_eq] using hx.2
    exact (hEq ⟨frontier_subset_closure hx,hCover (frontier_subset_closure hx)⟩).trans
      (by simp only [w,if_neg hxΩ])
end WeightedCalderon.CriticalRegularity
