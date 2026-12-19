module

public import EquicontinuousMeasureUpgrade
public import Mathlib.MeasureTheory.Measure.Comap

/-!
# Actual full-support measure on the physical closure

For an open set Omega, the original measure restricted to Omega, pulled back
to its closure subtype, has positive measure on every nonempty relative open
set. This uses actual open-set positivity and the defining property of closure;
it assumes no measure-zero boundary. The pullback preserves every error-set
measure, so actual convergence in measure transports to the compact closure.

Mathlib's measurable embeddings, restricted measures, closure topology and
uniform convergence are reused with attribution to their original authors
(Apache-2.0). Author: Codex AI primary Codex AI.
-/

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Topology

namespace WeightedCalderon

theorem closure_comap_restrict_measure_preimage
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (Ω : Set X) (hΩ : IsOpen Ω) (A : Set X) :
    ((μ.restrict Ω).comap ((↑) : closure Ω → X))
        (((↑) : closure Ω → X) ⁻¹' A) =
      (μ.restrict Ω) A := by
  rw [(MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).comap_apply]
  rw [Measure.restrict_apply' hΩ.measurableSet, Measure.restrict_apply' hΩ.measurableSet]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hxΩ⟩
    exact ⟨hz, hxΩ⟩
  · rintro ⟨hxA, hxΩ⟩
    exact ⟨⟨⟨x, subset_closure hxΩ⟩, hxA, rfl⟩, hxΩ⟩

theorem isOpenPosMeasure_closure_comap_restrict
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsOpenPosMeasure μ] (Ω : Set X) (hΩ : IsOpen Ω) :
    IsOpenPosMeasure ((μ.restrict Ω).comap ((↑) : closure Ω → X)) := by
  constructor
  intro V hV hVne
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨x, hx⟩ := hVne
  have hn : (O ∩ Ω).Nonempty :=
    mem_closure_iff_nhds.mp x.property O (hO.mem_nhds hx)
  rw [closure_comap_restrict_measure_preimage μ Ω hΩ O]
  rw [Measure.restrict_apply' hΩ.measurableSet]
  exact (hO.inter hΩ).measure_ne_zero μ hn

theorem tendstoInMeasure_closure_comap_restrict
    {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace E] (μ : Measure X) (Ω : Set X) (hΩ : IsOpen Ω)
    {l : Filter ι} {F : ι → X → E} {g : X → E}
    (hμ : TendstoInMeasure (μ.restrict Ω) F l g) :
    TendstoInMeasure ((μ.restrict Ω).comap ((↑) : closure Ω → X))
      (fun i x => F i x) l (fun x => g x) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  change Tendsto
    (fun i => ((μ.restrict Ω).comap ((↑) : closure Ω → X))
      (((↑) : closure Ω → X) ⁻¹' {x | ε ≤ dist (F i x) (g x)})) l (𝓝 0)
  simpa only [closure_comap_restrict_measure_preimage μ Ω hΩ] using
    (tendstoInMeasure_iff_dist.mp hμ ε hε)

theorem tendstoUniformlyOn_closure_of_tendstoInMeasure_equicontinuous
    {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace E]
    (μ : Measure X) [IsOpenPosMeasure μ] (Ω : Set X) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω))
    {l : Filter ι} {F : ι → X → E} {g : X → E}
    (hF : Equicontinuous (fun i (x : closure Ω) => F i x))
    (hg : ContinuousOn g (closure Ω))
    (hμ : TendstoInMeasure (μ.restrict Ω) F l g) :
    TendstoUniformlyOn F g l (closure Ω) := by
  letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hcompact
  letI : IsOpenPosMeasure ((μ.restrict Ω).comap ((↑) : closure Ω → X)) :=
    isOpenPosMeasure_closure_comap_restrict μ Ω hΩ
  have hu := tendstoUniformly_of_tendstoInMeasure_equicontinuous
    ((μ.restrict Ω).comap ((↑) : closure Ω → X)) hF
    (continuousOn_iff_continuous_restrict.mp hg)
    (tendstoInMeasure_closure_comap_restrict μ Ω hΩ hμ)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hu

end WeightedCalderon
