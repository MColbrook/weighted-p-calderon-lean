/-
The operator-valued Taylor proof adapts OpenAICalderon,
Proof/CalderonPatch/HarmonicRieszEvaluation.lean,
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause,
Copyright (c) 2026 Catalin I. Carstea and Lauri Oksanen.
The new argument transfers the bounds through an actual dense image;
no classical representatives of all completion vectors are assumed.
-/
module

public import WeakProblem
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Strong operator-norm smoothness of jets on a dense family.
Actual smooth scalar functions realize the jet maps on the dense image;
actual uniform compact jet bounds imply the operator Taylor estimate.
These are displayed generic hypotheses, derived for the actual tensor
family in HomogeneousFamilyJets. New dense-image bridge: Codex AI
Codex AI. -/

@[expose] public section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology

variable {n : ℕ}
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

local notation "B" k => ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ
local notation "Read" k => (H →L[ℝ] B k)
local notation "DRead" k => (Space n →L[ℝ] Read k)

local instance denseJetReadingNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (H →L[ℝ] B k) := ContinuousLinearMap.toNormedAddCommGroup
local instance denseJetReadingNormedSpace (k : ℕ) :
    NormedSpace ℝ (H →L[ℝ] B k) := ContinuousLinearMap.toNormedSpace
local instance denseJetDerivativeNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (Space n →L[ℝ] B k) := ContinuousLinearMap.toNormedAddCommGroup
local instance denseJetDerivativeNormedSpace (k : ℕ) :
    NormedSpace ℝ (Space n →L[ℝ] B k) := ContinuousLinearMap.toNormedSpace

 def denseJetCurry (k : ℕ) : (Read (k+1)) →L[ℝ] DRead k :=
  let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.flipₗᵢ ℝ H (Space n) (B k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ H _ _ curry)

 def denseJetDerivative (J : (k : ℕ) → Space n → Read k) (k : ℕ) (x : Space n) : DRead k :=
  denseJetCurry k (J (k+1) x)

 private theorem contDiffOn_iterated_open
    (V : Set (Space n)) (hV : IsOpen V) (f : Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k f) V := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ (Space n) ℝ).symm.contDiff.comp_contDiffOn hf
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space n) ℝ).symm.toContinuousLinearEquiv
    exact L.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hV (by simp))

variable (V : Set (Space n)) (hV : IsOpen V)
    (d : X →L[ℝ] H) (hd : DenseRange d)
    (f : X → Space n → ℝ) (hf : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (f z) V)
    (J : (k : ℕ) → Space n → H →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ)
    (hJ : ∀ k x, x ∈ V → ∀ z, J k x (d z) = iteratedFDeriv ℝ k (f z) x)
    (hbound : ∀ K : Set (Space n), IsCompact K → K ⊆ V → ∀ k : ℕ,
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : X, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (f z) x‖ ≤ A * ‖d z‖)

include hJ in
 theorem denseJetDerivative_apply (k : ℕ) {x : Space n} (hx : x ∈ V) (v : Space n) (z : X) :
    denseJetDerivative J k x v (d z) = fderiv ℝ (iteratedFDeriv ℝ k (f z)) x v := by
  unfold denseJetDerivative denseJetCurry
  change continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space n) ℝ
    (J (k+1) x (d z)) v = _
  rw [hJ (k+1) x hx z,fderiv_iteratedFDeriv]
  rfl

include hV hd hf hJ hbound in
 theorem hasFDerivAt_denseFamilyJets (k : ℕ) {x : Space n} (hx : x ∈ V) :
    HasFDerivAt (J k) (denseJetDerivative J k x) x := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let K₀ := Metric.closedBall x (r/2)
  have hK : K₀ ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hBall
  have hxx : x ∈ K₀ := Metric.mem_closedBall_self (by positivity)
  obtain ⟨A,hA,hBound⟩ := hbound K₀ (isCompact_closedBall _ _) hK (k+2)
  have hImage (y : Space n) (hy : y ∈ K₀) (z : X) :
      ‖(J k y - J k x - denseJetDerivative J k x (y-x)) (d z)‖ ≤
        (A * ‖y-x‖^2) * ‖d z‖ := by
    simp only [sub_apply,hJ k y (hK hy) z,hJ k x hx z,
      denseJetDerivative_apply V d f J hJ k hx (y-x) z]
    let v := iteratedFDeriv ℝ k (f z)
    let K₁ := Metric.closedBall x ‖y-x‖
    have hy1 : y ∈ K₁ := by exact le_of_eq (dist_eq_norm _ _)
    have hx1 : x ∈ K₁ := Metric.mem_closedBall_self (norm_nonneg _)
    have hK₁ : K₁ ⊆ K₀ := Metric.closedBall_subset_closedBall (by simpa [K₀,dist_eq_norm] using hy)
    have hv : ContDiffOn ℝ (⊤ : ℕ∞) v V := contDiffOn_iterated_open V hV (f z) (hf z) k
    have hv' : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ v) V := hv.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hV (by simp)
    have hB (t : Space n) (ht : t ∈ K₀) : ‖fderiv ℝ (fderiv ℝ v) t‖ ≤ A * ‖d z‖ := by
      change ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k (f z))) t‖ ≤ _
      have he : fderiv ℝ (iteratedFDeriv ℝ k (f z)) =
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space n) ℝ)
            ∘ iteratedFDeriv ℝ (k+1) (f z)) := fderiv_iteratedFDeriv
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space n) ℝ).toLinearIsometry
      have hs := contDiffOn_iterated_open V hV (f z) (hf z) (k+1)
      have hdt := (hs.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hK ht))
      have heq := (L.toContinuousLinearMap.hasFDerivAt.comp t hdt.hasFDerivAt).fderiv
      rw [he]
      change ‖fderiv ℝ (L.toContinuousLinearMap ∘ iteratedFDeriv ℝ (k+1) (f z)) t‖ ≤ _
      rw [heq]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc
        _ ≤ 1 * ‖fderiv ℝ (iteratedFDeriv ℝ (k+1) (f z)) t‖ :=
          mul_le_mul_of_nonneg_right L.norm_toContinuousLinearMap_le (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul,norm_fderiv_iteratedFDeriv]
          exact hBound z t ht
    have hDiff (t : Space n) (ht : t ∈ K₁) : ‖fderiv ℝ v t - fderiv ℝ v x‖ ≤
        (A * ‖d z‖) * ‖y-x‖ := by
      refine ((convex_closedBall x (r/2)).norm_image_sub_le_of_norm_fderiv_le
        (fun s hs => hv'.differentiableOn (by simp) |>.differentiableAt (hV.mem_nhds (hK hs)))
        hB hxx (hK₁ ht)).trans ?_
      exact mul_le_mul_of_nonneg_left (by simpa [K₁,dist_eq_norm] using ht)
        (mul_nonneg hA (norm_nonneg _))
    have hR := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun t ht => hv.differentiableOn (by simp) |>.differentiableAt (hV.mem_nhds (hK (hK₁ ht))))
      hDiff hx1 hy1
    change ‖v y - v x - fderiv ℝ v x (y-x)‖ ≤ _
    exact hR.trans_eq (by ring)
  have hE (y : Space n) (hy : y ∈ K₀) :
      ‖J k y - J k x - denseJetDerivative J k x (y-x)‖ ≤ A * ‖y-x‖^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    exact hd.induction (fun _ ⟨z,hz⟩ => hz ▸ hImage y hy z)
      (isClosed_le (by fun_prop) (by fun_prop)) u
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hSmall : ∀ᶠ y in 𝓝 x, A * ‖y-x‖ < ε := by
    have hcont : Continuous (fun y : Space n => A * ‖y-x‖) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm)
    have hAt : A * ‖x-x‖ < ε := by simpa using hε
    exact hcont.continuousAt.eventually (gt_mem_nhds hAt)
  filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < r/2),hSmall] with y hy hs
  exact (hE y hy).trans (by
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

include hV hd hf hJ hbound in
 theorem contDiffOn_denseFamilyJets (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (J k) V := by
  rw [contDiffOn_infty]
  suffices ∀ q k : ℕ, ContDiffOn ℝ q (J k) V by exact fun q => this q k
  intro q
  induction q with
  | zero =>
    intro j
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_denseFamilyJets V hV d hd f hf J hJ hbound j hx).continuousAt.continuousWithinAt
  | succ q ih =>
    intro j
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx => (hasFDerivAt_denseFamilyJets V hV d hd f hf J hJ hbound j hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hcomp := (denseJetCurry (n := n) (H := H) j).contDiff.comp_contDiffOn (ih (j+1))
    exact hcomp.congr fun x hx => by
      simpa only [denseJetDerivative,Function.comp_apply] using
        (hasFDerivAt_denseFamilyJets V hV d hd f hf J hJ hbound j hx).fderiv

end WeightedCalderon.GreenSource

end
