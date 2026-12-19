module

public import SourceExtension
public import SmoothVectorQuadraticComposition
public import MixedCoefficientWords

/-!
# Genuine local coefficient domains and preservation of all mixed derivatives

A smooth cutoff in the value variable extends a coefficient from
Rn x B(0,2 delta) to a globally smooth function. It agrees on a whole
neighbourhood of the closed delta ball, so every actual mixed derivative
there is unchanged. No spatial compact support or extension bound is assumed.
The cutoff is the checked SourceExtension construction, attributed there.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open Set Filter
open scoped Topology Sobolev ContDiff

noncomputable section

variable {n l r : ℕ}

theorem coefficientWord_eventuallyEq
    {C D : (ℝ^n) × (ℝ^l) → ℝ} {p : (ℝ^n) × (ℝ^l)}
    (h : C =ᶠ[𝓝 p] D) (w : List (Fin n ⊕ Fin l)) :
    coefficientWord w C =ᶠ[𝓝 p] coefficientWord w D := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact (ih.fderiv (𝕜 := ℝ)).mono (fun q hq =>
      congrArg (fun L => L (productCoordinateDirection i)) hq)

theorem vectorCoefficientWord_eq_of_eventuallyEq
    {C D : (ℝ^n) × (ℝ^l) → ℝ^r} {p : (ℝ^n) × (ℝ^l)}
    (h : C =ᶠ[𝓝 p] D) (w : List (Fin n ⊕ Fin l)) :
    vectorCoefficientWord w C p = vectorCoefficientWord w D p := by
  apply PiLp.ext
  intro a
  exact (coefficientWord_eventuallyEq
    (h.mono (fun _ hq => congrArg (fun v : ℝ^r => v a) hq)) w).eq_of_nhds

theorem contDiff_value_cutoff
    (O : Set (ℝ^l)) (hO : IsOpen O) (χ : ℝ^l → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (C : (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ContDiffOn ℝ ∞ C {p | p.2 ∈ O}) :
    ContDiff ℝ ∞ (fun p : (ℝ^n) × (ℝ^l) => χ p.2 • C p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 ∈ O
  · exact (hχ.comp contDiff_snd).contDiffAt.smul
      (hC.contDiffAt ((hO.preimage continuous_snd).mem_nhds hp))
  · have hpχ : p.2 ∉ tsupport χ := fun h => hp (hχO h)
    have hzero : (fun q : (ℝ^n) × (ℝ^l) => χ q.2 • C q) =ᶠ[𝓝 p] fun _ => 0 := by
      have hnh : {q : (ℝ^n) × (ℝ^l) | q.2 ∉ tsupport χ} ∈ 𝓝 p :=
        ((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds hpχ
      filter_upwards [hnh] with q hq
      have hz : χ q.2 = 0 := image_eq_zero_of_notMem_tsupport hq
      simp only [hz, zero_smul]
    exact (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : (ℝ^n) × (ℝ^l) => (0 : ℝ^r)) p)
      |>.congr_of_eventuallyEq hzero

theorem exists_global_coefficient_extension
    (δ : ℝ) (hδ : 0 < δ)
    (C : (ℝ^n) × (ℝ^l) → ℝ^r)
    (hC : ContDiffOn ℝ ∞ C {p | p.2 ∈ Metric.ball 0 (2 * δ)}) :
    ∃ D : (ℝ^n) × (ℝ^l) → ℝ^r, ContDiff ℝ ∞ D ∧
      ∀ p : (ℝ^n) × (ℝ^l), p.2 ∈ Metric.closedBall 0 δ →
        D =ᶠ[𝓝 p] C := by
  have hsub : Metric.closedBall (0 : ℝ^l) δ ⊆ Metric.ball 0 (2 * δ) := by
    intro z hz
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
  obtain ⟨χ,V,hχ,_,hχO,hV,hKV,_,hχone,_⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (Metric.closedBall (0 : ℝ^l) δ) (Metric.ball 0 (2 * δ))
      (isCompact_closedBall _ _) Metric.isOpen_ball hsub
  refine ⟨fun p => χ p.2 • C p,
    contDiff_value_cutoff _ Metric.isOpen_ball χ hχ hχO C hC, ?_⟩
  intro p hp
  have hnh : {q : (ℝ^n) × (ℝ^l) | q.2 ∈ V} ∈ 𝓝 p :=
    (hV.preimage continuous_snd).mem_nhds (hKV hp)
  filter_upwards [hnh] with q hq
  rw [hχone hq, one_smul]

theorem vectorCoefficientWord_congr_perm
    {C : (ℝ^n) × (ℝ^l) → ℝ^r} (hC : ContDiff ℝ ∞ C)
    {α β : List (Fin n ⊕ Fin l)} (hperm : α.Perm β) :
    vectorCoefficientWord α C = vectorCoefficientWord β C := by
  funext p
  apply PiLp.ext
  intro a
  exact congrFun (coefficientWord_congr_perm
    ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hC) hperm) p

theorem vectorCoefficientWord_bound_of_spatial_value_bounds
    {C : (ℝ^n) × (ℝ^l) → ℝ^r} (hC : ContDiff ℝ ∞ C)
    (S : Set ((ℝ^n) × (ℝ^l))) (N : ℕ) (A : ℝ)
    (hbound : ∀ α : List (Fin n), ∀ β : List (Fin l),
      α.length + β.length ≤ N → ∀ p ∈ S,
        ‖vectorCoefficientWord (α.map Sum.inl ++ β.map Sum.inr) C p‖ ≤ A) :
    ∀ w : List (Fin n ⊕ Fin l), w.length ≤ N → ∀ p ∈ S,
      ‖vectorCoefficientWord w C p‖ ≤ A := by
  intro w hw p hp
  rw [vectorCoefficientWord_congr_perm hC (coefficientWord_normal_perm w)]
  exact hbound _ _ (by rwa [coefficientWord_normal_order]) p hp


end

end WeightedCalderon.Nonlinear
