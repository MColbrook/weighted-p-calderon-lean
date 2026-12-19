module

public import ClosedPointwiseMultiplier

/-! Closedness of a genuine continuous scalar composition under actual Lp
limits. Adapted from the attributed two-subsequence proof in
ClosedPointwiseMultiplier, Codex AI; Mathlib's Lp
convergence in measure and AE subsequences (Degenne/Ying, Apache-2.0).
No composition convergence or almost-everywhere limit is assumed.
New assembly: Codex AI. -/

set_option autoImplicit false
@[expose] public section

namespace WeightedCalderon.PointwiseClosed

open MeasureTheory Filter
open scoped ENNReal Topology

 theorem ae_scalar_comp_of_tendsto_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P Q : ENNReal} [Fact (1 ≤ P)] [Fact (1 ≤ Q)]
    (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (u : ℕ → Lp ℝ P μ) (v : ℕ → Lp ℝ Q μ)
    (U : Lp ℝ P μ) (V : Lp ℝ Q μ)
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (hrel : ∀ i, (fun x ↦ ψ (u i x)) =ᵐ[μ] (v i : X → ℝ)) :
    (fun x ↦ ψ (U x)) =ᵐ[μ] (V : X → ℝ) := by
  obtain ⟨i,hi,hui⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨j,hj,hvj⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hseq : ∀ᵐ x ∂μ, ∀ k, ψ (u (i (j k)) x) = v (i (j k)) x :=
    ae_all_iff.mpr (fun k ↦ hrel (i (j k)))
  filter_upwards [hui,hvj,hseq] with x hux hvx hrx
  have hp := (hψ.tendsto (U x)).comp (hux.comp hj.tendsto_atTop)
  exact tendsto_nhds_unique (hp.congr (fun k ↦ hrx k)) hvx

end WeightedCalderon.PointwiseClosed
