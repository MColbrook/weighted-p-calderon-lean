module

public import AtlasFlattenTail

/-! Negation of genuine core representatives is transported by the actual
restricted chart quasi-measure-preserving map; an interior AE identity is
not evaluated on a boundary point or at an arbitrary inverse image. Native
trace linearity provides the negative signed cap. These facts give genuine
negative component-tail admissibility of the ACTUAL atlas flatten.
Reuse attributed actual Sobolev/Lp/chart/trace proofs through the imports;
new assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Extension.C1.BoundaryPiece
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_chart_core_ae_neg {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (U : WkpSpaceOn (m+1) 1 2 Ω)
    (R : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hR : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ @boundarySupportInTarget (m+1) inferInstance Ω A a →
        baseRepresentative R y=baseRepresentative U ((A.chart a).symm y)) :
    ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ @boundarySupportInTarget (m+1) inferInstance Ω A a →
        baseRepresentative (-R) y=baseRepresentative (-U) ((A.chart a).symm y) := by
  letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω := A
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hs : E.source ⊆ Ω := fun _ hx => hx.2
  have hUneg : baseRepresentative (-U)=ᵐ[domainMeasure (m+1) Ω]
      fun x => -baseRepresentative U x := by
    change (wkpBaseCoordinateCLM (-U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hRneg : baseRepresentative (-R)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
      fun y => -baseRepresentative R y := by
    change (wkpBaseCoordinateCLM (-R) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hcomp : (fun y => baseRepresentative (-U) ((A.chart a).symm y))
      =ᵐ[domainMeasure (m+1) E.target]
        fun y => -baseRepresentative U ((A.chart a).symm y) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hs hUneg)
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hcomp
  filter_upwards [hR,hRneg,ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper (m+1))] with y hr hn hc hyupper hyK
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨boundarySupportInTarget_subset_target a hyK,hyupper⟩
  rw [hn,hr hyK,hc hyE]

 theorem actual_negative_trace_le_of_abs_bound {m : ℕ}
    (R : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ)
    (hR : ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m R y|≤k) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m (-R) y ≤ k := by
  have hn : (trace m (-R) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => -trace m R y := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [hn,hR] with y hy hb
  rw [hy]
  exact (neg_le_abs _).trans hb

 theorem actual_atlas_flatten_negative_upperTail_mem_H10 {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
    (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (U : WkpSpaceOn (m+1) 1 2 Ω)
    (R : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (hR : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      y ∈ @boundarySupportInTarget (m+1) inferInstance Ω A a →
        baseRepresentative R y=baseRepresentative U ((A.chart a).symm y))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m R y|≤k) :
    @flattenCLM (m+1) (2 : ENNReal) Ω inferInstance inferInstance A a
      (actualPhysicalUpperTail A k (-U)) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule :=
  actual_atlas_flatten_upperTail_mem_H10 A a hei (-U) (-R) k hk
    (actual_chart_core_ae_neg A a U R hR) (actual_negative_trace_le_of_abs_bound R k htrace)

end WeightedCalderon.CriticalRegularity
