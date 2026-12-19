module
public import FiniteBoxLocalSignedOrthants
public import SmoothTransverseLipschitzGraph
public import SmoothHomeomorphDerivativeFrame

/-! Smooth pullback of finite rectangular Lipschitz windows, with the literal
linear-coordinate graph definition. The actual derivative/inverse derivative
gives one common transverse frame. Each active coordinate face has a positive
normal derivative in that SAME frame; genuine C1 implicit heights and finite
min/max give the Lipschitz graph. No weaker bi-Lipschitz-chart predicate is used.
Codex AI; attributed PDEAtlas implicit-side calculus
and Mathlib Frechet chain rules reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_boxes_smooth_preimage_lipschitz_boundary
    {n : ℕ} {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₜ (Fin (n+1) → ℝ))
    (he : ContDiff ℝ 1 e) (hei : ContDiff ℝ 1 e.symm)
    (s : Finset I) (a b : I → Fin (n+1) → ℝ)
    (hwidth : ∀ i ∈ s, ∀ j, a i j < b i j)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, ∀ j, b i j ≠ a k j) :
    HasAmbientLipschitzGraphBoundary n
      (e ⁻¹' (⋃ i ∈ s, openCoordinateBox (a i) (b i))) := by
  classical
  let V := ⋃ i ∈ s, openCoordinateBox (a i) (b i)
  intro x hx
  have hex : e x ∈ frontier V := by
    have hEq := e.preimage_frontier V
    rw [← hEq] at hx
    exact hx
  obtain ⟨u, t, sig, hun, ht, hsig, horth⟩ :=
    finite_boxes_local_signed_orthants s a b hwidth hsep (e x) hex
  let Df := smoothHomeomorphDerivativeEquiv e he hei x
  let A := Df.trans (signedNormalShear sig hsig)
  let f (j : Fin (n+1)) : E → ℝ := fun y => sig j * (e y j - e x j)
  have hDf : Df.toContinuousLinearMap = fderiv ℝ e x := by
    apply ContinuousLinearMap.ext
    intro y
    exact smoothHomeomorphDerivativeEquiv_apply e he hei x y
  have hder : HasFDerivAt e Df.toContinuousLinearMap x := by
    rw [hDf]
    exact (he.differentiable one_ne_zero x).hasFDerivAt
  have hA (z : (Fin n → ℝ) × ℝ) :
      Df (A.symm z) = (signedNormalShear sig hsig).symm z := by
    change Df (Df.symm ((signedNormalShear sig hsig).symm z)) = _
    exact Df.apply_symm_apply _
  have hnormal (j : Fin (n+1)) :
      (signedNormalShear sig hsig).symm (0, 1) j = sig j := by
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [signedNormalShear]
  have hf (j : Fin (n+1)) : ContDiff ℝ 1 (f j) := by
    let pj : (Fin (n+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact contDiff_const.mul ((pj.contDiff.comp he).sub contDiff_const)
  have hpartial (j : Fin (n+1)) :
      0 < fderiv ℝ (fun z => f j (A.symm z)) (A x) (0, 1) := by
    let pj : (Fin (n+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hdAt : HasFDerivAt e Df.toContinuousLinearMap (A.symm (A x)) := by
      simpa only [A.symm_apply_apply] using hder
    have hcoord := pj.hasFDerivAt.comp (A.symm (A x)) hdAt
    have hface := (hcoord.sub_const (e x j)).const_mul (sig j)
    have hchain := hface.comp (A x) A.symm.hasFDerivAt
    have hfd : fderiv ℝ (fun z => f j (A.symm z)) (A x) =
        ((sig j • pj.comp Df.toContinuousLinearMap).comp A.symm.toContinuousLinearMap) := by
      simpa only [Function.comp_def, f, pj, ContinuousLinearMap.proj_apply] using hchain.fderiv
    rw [hfd]
    change 0 < sig j * (Df (A.symm (0, 1)) j)
    rw [hA, hnormal]
    nlinarith [hsig j]
  have hfaceGraphs (j : Fin (n+1)) :
      ∃ (K : NNReal) (g : (Fin n → ℝ) → ℝ), LipschitzWith K g ∧
        (A x).2 = g (A x).1 ∧
        ∀ᶠ y in 𝓝 x, 0 < f j y ↔ g (A y).1 < (A y).2 := by
    obtain ⟨K, g, hg, hxg, hlocal⟩ :=
      exists_lipschitz_graph_of_positive_transverse_derivative (f j) (hf j) A x (hpartial j)
    refine ⟨K, g, hg, hxg, ?_⟩
    have hz : f j x = 0 := by simp [f]
    simpa only [hz] using hlocal
  choose Kj gj hgj hxgj hgjlocal using hfaceGraphs
  obtain ⟨K, g, hg, hread⟩ := exists_finite_lipschitz_union_height u hun t ht
    (fun _ j => gj j) (fun _ _ j _ => ⟨Kj j, hgj j⟩)
  have hgt (j : Fin (n+1)) : gj j (A x).1 = (A x).2 := (hxgj j).symm
  have hcut (z : ℝ) : (A x).2 < z ↔ g (A x).1 < z := by
    rw [← hread]
    simp only [hgt]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hun
      exact ⟨i, hi, fun _ _ => hz⟩
    · rintro ⟨i, hi, hz⟩
      obtain ⟨j, hj⟩ := ht i hi
      exact hz j hj
  have hxg : (A x).2 = g (A x).1 :=
    le_antisymm
      (le_of_not_gt (fun h => lt_irrefl _ ((hcut _).mpr h)))
      (le_of_not_gt (fun h => lt_irrefl _ ((hcut _).mp h)))
  have horthPull : ∀ᶠ y in 𝓝 x, y ∈ e ⁻¹' V ↔
      ∃ i ∈ u, ∀ j ∈ t i, 0 < f j y := by
    have h := e.continuous.continuousAt.eventually horth
    simpa only [f, V, Set.mem_preimage] using h
  refine ⟨A, K, g, hg, hxg, ?_⟩
  filter_upwards [horthPull, Filter.eventually_all.mpr hgjlocal] with y hy hfaces
  rw [hy, ← hread]
  constructor
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, hi, fun j hjt => (hfaces j).mp (hj j hjt)⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, hi, fun j hjt => (hfaces j).mpr (hj j hjt)⟩

end WeightedCalderon.ObservationGeometry
