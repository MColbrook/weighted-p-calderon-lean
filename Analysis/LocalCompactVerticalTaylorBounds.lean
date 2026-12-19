module
public import CompactVerticalTaylorBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic
/-! Uniform vertical Taylor bounds from actual joint smoothness and compactness.
One bound is constructed before every parameter. No derivative budget is supplied.
The zero-jet corollary retains the genuine first vertical derivative cancellation;
the metric application must derive it from normal-coordinate identities.
Mathlib MeanValue and compactness proofs (Apache-2.0) are reused. New assembly:
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_local_compact_vertical_second_order_bounds
    (S : Set (P × E)) (hS : IsOpen S)
    (f : P × E → F) (hf : ContDiffOn ℝ ∞ f S)
    (K : Set P) (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r)
    (hKS : K ×ˢ closedBall (0 : E) r ⊆ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ z ∈ closedBall (0 : E) r,
      ‖fderiv ℝ f (q,z) - fderiv ℝ f (q,0)‖ ≤ C * ‖z‖ ∧
      ‖f (q,z) - f (q,0) - (fderiv ℝ f (q,0)) (0,z)‖ ≤ C * ‖z‖ ^ 2 := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen (m := ∞) hS (by simp)
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (K ×ˢ closedBall (0 : E) r) :=
    ((hD.fderiv_of_isOpen (m := ∞) hS (by simp)).continuousOn).mono hKS
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ f)) (by simpa using! hDD)
  let C : ℝ := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hBound (p : P × E) (hp : p ∈ K ×ˢ closedBall (0 : E) r) :
      ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C :=
    (hM p hp).trans (le_max_right _ _)
  have hNorm (q : P) (z : E) : ‖(q,z)-(q,0)‖ = ‖z‖ := by
    change max ‖q-q‖ ‖z-(0 : E)‖ = ‖z‖
    simp
  have hTube (q : P) (hq : q ∈ K) (t : ℝ) (ht : t ≤ r) :
      ({q} : Set P) ×ˢ closedBall (0 : E) t ⊆ S := by
    intro p hp
    have he : p.1 = q := mem_singleton_iff.mp hp.1
    exact hKS ⟨by simpa only [he] using hq, closedBall_subset_closedBall ht hp.2⟩
  have hDiff (q : P) (hq : q ∈ K) (z : E) (hz : z ∈ closedBall (0 : E) r) :
      ‖fderiv ℝ f (q,z) - fderiv ℝ f (q,0)‖ ≤ C * ‖z‖ := by
    let V : Set (P × E) := ({q} : Set P) ×ˢ closedBall (0 : E) r
    have hV : Convex ℝ V := (convex_singleton q).prod (convex_closedBall (0 : E) r)
    have h0 : (q,0) ∈ V := ⟨by simp, by simpa using hr⟩
    have hzV : (q,z) ∈ V := ⟨by simp,hz⟩
    have hB (p : P × E) (hp : p ∈ V) : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C := by
      have he : p.1 = q := mem_singleton_iff.mp hp.1
      exact hBound p ⟨by simpa only [he] using hq,hp.2⟩
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ f) (s := V)
      (fun p hp => (hD.contDiffAt (hS.mem_nhds (hTube q hq r le_rfl hp))).differentiableAt (by simp)) hB hV h0 hzV
    simpa only [hNorm] using hm
  refine ⟨C,hC,?_⟩
  intro q hq z hz
  refine ⟨hDiff q hq z hz,?_⟩
  let V : Set (P × E) := ({q} : Set P) ×ˢ closedBall (0 : E) ‖z‖
  have hV : Convex ℝ V := (convex_singleton q).prod (convex_closedBall (0 : E) ‖z‖)
  have h0 : (q,0) ∈ V := ⟨by simp,by simp⟩
  have hzV : (q,z) ∈ V := ⟨by simp,by simp⟩
  have hB (p : P × E) (hp : p ∈ V) :
      ‖fderiv ℝ f p - fderiv ℝ f (q,0)‖ ≤ C * ‖z‖ := by
    have he : p.1 = q := mem_singleton_iff.mp hp.1
    have hn : ‖p.2‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp hp.2
    have hpR : p.2 ∈ closedBall (0 : E) r :=
      mem_closedBall_zero_iff.mpr (hn.trans (mem_closedBall_zero_iff.mp hz))
    have hd := hDiff q hq p.2 hpR
    have hpEq : (q,p.2) = p := Prod.ext he.symm rfl
    rw [hpEq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hn hC)
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := f) (s := V) (φ := fderiv ℝ f (q,0))
    (fun p hp => (hf.contDiffAt (hS.mem_nhds (hTube q hq ‖z‖ (mem_closedBall_zero_iff.mp hz) hp))).differentiableAt (by simp)) hB hV h0 hzV
  have hs : (q,z)-(q,0) = (0,z) := by ext <;> simp
  have hn : ‖((0 : P),z)‖ = ‖z‖ := by change max ‖(0 : P)‖ ‖z‖ = ‖z‖; simp
  simpa only [hs,hn,pow_two,mul_assoc] using hm

theorem exists_local_compact_vertical_zero_jet_bounds
    (S : Set (P × E)) (hS : IsOpen S)
    (f : P × E → F) (hf : ContDiffOn ℝ ∞ f S)
    (K : Set P) (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r)
    (hKS : K ×ˢ closedBall (0 : E) r ⊆ S)
    (hzero : ∀ q ∈ K, ∀ v : E, (fderiv ℝ f (q,0)) (0,v) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ z ∈ closedBall (0 : E) r,
      ‖f (q,z)-f (q,0)‖ ≤ C * ‖z‖ ^ 2 ∧
      ∀ v : E, ‖(fderiv ℝ f (q,z)) (0,v)‖ ≤ C * ‖z‖ * ‖v‖ := by
  obtain ⟨C,hC,hB⟩ := exists_local_compact_vertical_second_order_bounds S hS f hf K hK r hr hKS
  refine ⟨C,hC,?_⟩
  intro q hq z hz
  obtain ⟨hD,hR⟩ := hB q hq z hz
  refine ⟨?_,?_⟩
  · simpa only [hzero q hq z,sub_zero] using hR
  · intro v
    have hn : ‖((0 : P),v)‖ = ‖v‖ := by change max ‖(0 : P)‖ ‖v‖ = ‖v‖; simp
    calc
      ‖(fderiv ℝ f (q,z)) (0,v)‖ =
          ‖(fderiv ℝ f (q,z)-fderiv ℝ f (q,0)) (0,v)‖ := by
        simp only [ContinuousLinearMap.sub_apply,hzero q hq v,sub_zero]
      _ ≤ ‖fderiv ℝ f (q,z)-fderiv ℝ f (q,0)‖ * ‖((0 : P),v)‖ :=
        (fderiv ℝ f (q,z)-fderiv ℝ f (q,0)).le_opNorm _
      _ ≤ (C * ‖z‖) * ‖v‖ := by
        rw [hn]
        exact mul_le_mul_of_nonneg_right hD (norm_nonneg v)
      _ = C * ‖z‖ * ‖v‖ := rfl

end WeightedCalderon.DistributionRegularity
