module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Equicontinuity upgrades actual convergence in measure

The measure has full topological support through the genuine Mathlib
`IsOpenPosMeasure` class. Equicontinuity and a continuous limit turn convergence
in measure into pointwise convergence; compactness then gives uniform convergence.
No finite-measure, pointwise-convergence, or uniform-convergence certificate is
assumed.

The proof uses Mathlib's measure convergence, positive open sets, and
`Equicontinuous.tendsto_uniformFun_iff_pi` (Arzela--Ascoli), rather than a new axiom.
These imported results retain their original authors and Apache-2.0 notices.
-/

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Topology

namespace WeightedCalderon

theorem tendsto_pointwise_of_tendstoInMeasure_equicontinuous
    {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [PseudoMetricSpace E]
    (μ : Measure X) [IsOpenPosMeasure μ]
    {l : Filter ι} {F : ι → X → E} {g : X → E}
    (hF : Equicontinuous F) (hg : Continuous g)
    (hμ : TendstoInMeasure μ F l g) :
    ∀ x, Tendsto (fun i => F i x) l (𝓝 (g x)) := by
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have hu : ∀ᶠ y in 𝓝 x, ∀ i, dist (F i x) (F i y) < ε / 3 :=
    Metric.equicontinuousAt_iff_right.mp (hF x) (ε / 3) he
  have hv : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < ε / 3 :=
    Metric.tendsto_nhds.mp (hg.tendsto x) (ε / 3) he
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp (hu.and hv)
  have hpos : 0 < μ V := hVopen.measure_pos μ ⟨x, hxV⟩
  have hm := (tendstoInMeasure_iff_dist.mp hμ) (ε / 3) he
  have hsmall : ∀ᶠ i in l, μ {y | ε / 3 ≤ dist (F i y) (g y)} < μ V :=
    hm.eventually (gt_mem_nhds hpos)
  filter_upwards [hsmall] with i hi
  by_contra hb
  have hεdist : ε ≤ dist (F i x) (g x) := le_of_not_gt hb
  have hsub : V ⊆ {y | ε / 3 ≤ dist (F i y) (g y)} := by
    intro y hy
    rcases hVsub hy with ⟨hyF, hyg⟩
    by_contra hbad
    have hlt : dist (F i y) (g y) < ε / 3 := lt_of_not_ge hbad
    have hleft := hyF i
    have ht : dist (F i x) (g x) ≤
        dist (F i x) (F i y) + dist (F i y) (g y) + dist (g y) (g x) := by
      calc
        _ ≤ dist (F i x) (F i y) + dist (F i y) (g x) := dist_triangle _ _ _
        _ ≤ dist (F i x) (F i y) +
            (dist (F i y) (g y) + dist (g y) (g x)) :=
          by linarith only [dist_triangle (F i y) (g y) (g x)]
        _ = _ := by ring
    linarith
  exact not_lt_of_ge (measure_mono hsub) hi

theorem tendstoUniformly_of_tendstoInMeasure_equicontinuous
    {X E ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [PseudoMetricSpace E]
    (μ : Measure X) [IsOpenPosMeasure μ]
    {l : Filter ι} {F : ι → X → E} {g : X → E}
    (hF : Equicontinuous F) (hg : Continuous g)
    (hμ : TendstoInMeasure μ F l g) :
    TendstoUniformly F g l := by
  have hp : Tendsto F l (𝓝 g) :=
    tendsto_pi_nhds.2 (tendsto_pointwise_of_tendstoInMeasure_equicontinuous μ hF hg hμ)
  have hu := (hF.tendsto_uniformFun_iff_pi l g).2 hp
  simpa only [Function.comp_def, UniformFun.toFun_ofFun] using
    (UniformFun.tendsto_iff_tendstoUniformly.mp hu)

end WeightedCalderon
