module

public import CappedUniformMinimizerEnergy
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Analysis.Calculus.Gradient

/-!
# Construct the actual native H1 prescribed datum from ambient smooth data

A genuine smooth compact extension agrees on a whole neighbourhood of the
closed bounded domain. The native graph constructor identifies both its
base and its actual weak gradient. The prescribed-gradient budget is
constructed from compact smoothness, with no supplied Sobolev certificate.
Reuse: PDEAtlas's proved smooth native-graph constructor, pinned commit
5667695a5658fd715b2b0066e961f33fe056b258, Apache-2.0; Mathlib cutoff/gradient.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_native_H1_smooth_prescribed_datum {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ (G : WkpSpaceOn n 1 2 Ω) (B : ℝ), 0 ≤ B ∧
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f ∧
      (wkpGradientCLM G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n Ω] gradient f ∧
      (∀ᵐ x ∂domainMeasure n Ω, ‖wkpGradientCLM G x‖ ≤ B) := by
  obtain ⟨χ, V, hχ, hχc, _, hV, hKV, _, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact (closure Ω) univ hΩb.isCompact_closure isOpen_univ
      (subset_univ _)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => χ x * f x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hχ.mul hf
  have hgc : HasCompactSupport g := hχc.mul_right
  let G : WkpSpaceOn n 1 2 Ω := mkWkpSpaceOnOfContDiff g hg hgc
  have hbase : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] g := by
    simpa only [wkpBaseCoordinateCLM_apply, G, baseIndex_toList, PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := 1) (p := (2 : ENNReal)) (Ω := Ω) g hg hgc (baseIndex n 1)
  have hrow : ∀ᵐ x ∂domainMeasure n Ω, ∀ i : Fin n,
      (G : WkpAmbientOn n 1 2 Ω) (singleDerivIndex n i) x = PDE.partialDeriv i g x := by
    apply ae_all_iff.2
    intro i
    simpa only [G, singleDerivIndex_toList, PDE.iteratedPartialDeriv] using!
      mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := 1) (p := (2 : ENNReal)) (Ω := Ω) g hg hgc (singleDerivIndex n i)
  have hgrad : (wkpGradientCLM G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n Ω] gradient g := by
    filter_upwards [wkpGradientCLM_apply_ae G, hrow] with x hx hrowx
    ext i
    exact (hx i).trans ((hrowx i).trans (PDE.gradient_apply_eq_partialDeriv g x i).symm)
  have hmatch (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
      g =ᶠ[𝓝 x] f := by
    filter_upwards [hV.mem_nhds (hKV (subset_closure hx))] with y hy
    change χ y * f y = f y
    rw [hχone hy, one_mul]
  obtain ⟨_, B, _, hB, hbound⟩ := smooth_compact_scalar_and_gradient_bounds g hg hgc
  refine ⟨G, B, hB, ?_, ?_, ?_⟩
  · filter_upwards [hbase, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact hx.trans (hmatch x hxΩ).eq_of_nhds
  · filter_upwards [hgrad, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact hx.trans (hmatch x hxΩ).gradient_eq
  · filter_upwards [hgrad] with x hx
    rw [hx]
    exact (hbound x).2


end WeightedCalderon.CriticalRegularity
