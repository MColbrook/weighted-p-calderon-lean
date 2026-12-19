module

public import Mathlib

/-!
# Closedness of an actual pointwise continuous linear multiplier

No global operator-norm bound is needed: simultaneous strong Lp convergence
of a field and its pointwise multiplied field has an almost-everywhere
subsequence, and pointwise continuity identifies the limit. This is the
closed-graph step for the manuscript's unbounded singular square-root tensor.
The coefficient is an actual continuous linear map at each point, not an
assumed measurable multiplication operator.

The proof reuses Mathlib's Lp convergence-in-measure and almost-everywhere
subsequence theorems (Remy Degenne and Kexing Ying, Apache-2.0). New bridge:
Codex AI, checked in the exact pinned environment.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.PointwiseClosed

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)]

 theorem ae_multiplier_of_tendsto_Lp
    (A : X → E →L[ℝ] F)
    (g : ℕ → Lp E P μ) (z : ℕ → Lp F Q μ)
    (G : Lp E P μ) (Z : Lp F Q μ)
    (hg : Tendsto g atTop (𝓝 G)) (hz : Tendsto z atTop (𝓝 Z))
    (hrel : ∀ i, (fun x => A x (g i x)) =ᵐ[μ] (z i : X → F)) :
    (fun x => A x (G x)) =ᵐ[μ] (Z : X → F) := by
  obtain ⟨i, hi, hgi⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  obtain ⟨j, hj, hzj⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hz.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hseq : ∀ᵐ x ∂μ, ∀ k, A x (g (i (j k)) x) = z (i (j k)) x :=
    ae_all_iff.mpr (fun k => hrel (i (j k)))
  filter_upwards [hgi, hzj, hseq] with x hxg hxz hxr
  have hA : Tendsto (fun k => A x (g (i (j k)) x)) atTop (𝓝 (A x (G x))) :=
    ((A x).continuous.tendsto (G x)).comp (hxg.comp hj.tendsto_atTop)
  exact tendsto_nhds_unique (hA.congr (fun k => hxr k)) hxz

 theorem ae_closed_constraint_of_tendsto_Lp
    (C : X → Set E) (hC : ∀ x, IsClosed (C x))
    (g : ℕ → Lp E P μ) (G : Lp E P μ)
    (hg : Tendsto g atTop (𝓝 G))
    (hseq : ∀ i, ∀ᵐ x ∂μ, g i x ∈ C x) :
    ∀ᵐ x ∂μ, G x ∈ C x := by
  obtain ⟨i, _, hgi⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hs : ∀ᵐ x ∂μ, ∀ k, g (i k) x ∈ C x :=
    ae_all_iff.mpr (fun k => hseq (i k))
  filter_upwards [hgi, hs] with x hx hxs
  exact (hC x).mem_of_tendsto hx (Eventually.of_forall hxs)

 theorem ae_zero_on_set_of_tendsto_Lp
    (S : Set X) (g : ℕ → Lp E P μ) (G : Lp E P μ)
    (hg : Tendsto g atTop (𝓝 G))
    (hseq : ∀ i, ∀ᵐ x ∂μ, x ∈ S → g i x = 0) :
    ∀ᵐ x ∂μ, x ∈ S → G x = 0 := by
  classical
  let C : X → Set E := fun x => if x ∈ S then {0} else Set.univ
  have hC (x : X) : IsClosed (C x) := by
    by_cases hx : x ∈ S <;> simp only [C, hx, ite_true, ite_false]
    · exact isClosed_singleton
    · exact isClosed_univ
  have hmem : ∀ i, ∀ᵐ x ∂μ, g i x ∈ C x := by
    intro i
    filter_upwards [hseq i] with x hx
    by_cases hs : x ∈ S
    · simpa only [C, hs, ite_true, mem_singleton_iff] using hx hs
    · simp only [C, hs, ite_false, mem_univ]
  filter_upwards [ae_closed_constraint_of_tendsto_Lp C hC g G hg hmem] with x hx hs
  simpa only [C, hs, ite_true, mem_singleton_iff] using hx

end WeightedCalderon.PointwiseClosed

end
