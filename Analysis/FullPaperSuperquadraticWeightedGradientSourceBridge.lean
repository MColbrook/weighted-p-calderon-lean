module
public import production_contract_full.EnergySobolevVocabulary
public import FullPaperMatrixSourceBridge
public import FullPaperWeakDNSourceBridge
public import WeightedGradientCompletion
public import TraceToGraph
/-! The pure weighted-gradient completion is the SAME actual native completion
in the superquadratic regime. Both inclusions use the full zero-trace
representative/graph correspondence, not a smooth-only surrogate.
Codex AI; actual graph, tensor multiplier and closure
proofs retain their attributed source implementations. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon EllipticPdes MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem weightedGradientRange_eq_superquadratic_source
    (Ω : TopologicalSpace.Opens (Space n)) (C : ℝ) (hp : 2<p) (hC : 0≤C)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγnonneg : ∀ᵐ x ∂domainMeasure Ω,0≤γ x)
    (hγC : ∀ᵐ x ∂domainMeasure Ω,γ x≤C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure Ω)) :
    weightedGradientRange Ω p γ a =
      (Set.range (WeightedCompletion.zeroWeightedGradient
        (μ := (volume : Measure (Space n))) (Ω := (Ω : Set (Space n)))
        C hp hC γ a hγm hγnonneg hγC ha) :
          Set (Lp (Space n) 2 (domainMeasure Ω))) := by
  have hp1 : 1<p := by linarith
  have hNot : ¬p<2 := not_lt.mpr hp.le
  ext z
  constructor
  · rintro ⟨w,h,hCorr,hz⟩
    have hClass : MemW1p Ω p w h ∧ HasZeroTrace Ω p w h := by
      simpa only [IsWeightedCorrection,if_neg hNot] using hCorr
    obtain ⟨U,_hUw,hUh⟩ := WeakProblem.hasZeroTrace_exists_graph hp1
      ((memW1p_iff_source Ω p w h).mp hClass.1) hClass.2
    refine ⟨U,?_⟩
    apply Lp.ext
    have ht := coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
      (DirichletGraph.vectorGradient U)
    filter_upwards [ht,hUh,hz] with x htx hux hzx
    change tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
      (DirichletGraph.vectorGradient U) x=z x
    change DirichletGraph.vectorGradient U x=h x at hux
    rw [htx,hux,tensorSqrt_apply]
    exact hzx.symm
  · rintro ⟨U,rfl⟩
    refine ⟨WeakProblem.graphValue U,WeakProblem.graphGradient U,?_,?_⟩
    · simp only [IsWeightedCorrection,if_neg hNot]
      exact ⟨(memW1p_iff_source Ω p _ _).mpr (WeakProblem.graph_memW1p hp1 U),
        WeakProblem.graph_hasZeroTrace hp1 U⟩
    · have ht := coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
        (DirichletGraph.vectorGradient U)
      filter_upwards [ht] with x hx
      change tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
        (DirichletGraph.vectorGradient U) x=_
      rw [hx,tensorSqrt_apply]
      rfl

theorem weightedGradientSpace_eq_superquadratic_source
    (Ω : TopologicalSpace.Opens (Space n)) (C : ℝ) (hp : 2<p) (hC : 0≤C)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγm : AEStronglyMeasurable γ (domainMeasure Ω))
    (hγnonneg : ∀ᵐ x ∂domainMeasure Ω,0≤γ x)
    (hγC : ∀ᵐ x ∂domainMeasure Ω,γ x≤C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure Ω)) :
    weightedGradientSpace Ω p γ a =
      (WeightedCompletion.weightedGradientClosure
        (μ := (volume : Measure (Space n))) (Ω := (Ω : Set (Space n)))
        C hp hC γ a hγm hγnonneg hγC ha).toSubmodule := by
  let Z := WeightedCompletion.zeroWeightedGradient
    (μ := (volume : Measure (Space n))) (Ω := (Ω : Set (Space n)))
      C hp hC γ a hγm hγnonneg hγC ha
  have hSpan : Submodule.span ℝ (Set.range Z) =
      LinearMap.range Z := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun x hx => hx)
    · intro x hx
      exact Submodule.subset_span hx
  unfold weightedGradientSpace
  rw [weightedGradientRange_eq_superquadratic_source Ω C hp hC γ a hγm hγnonneg hγC ha]
  rw [hSpan]
  rfl

end PalomarPaper
end
