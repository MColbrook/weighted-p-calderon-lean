module
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Operators
/-! Actual paired Sobolev graph by continuous linear inclusions and addition.
Every true derivative row is retained. This reuses the pinned PDEAtlas
Banach-valued graph and Mathlib product linear maps. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem exists_actual_native_paired_vector_graph {n k : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : W^{k,p}(Ω; E)) (Y : W^{k,p}(Ω; F)) :
    ∃ Z : W^{k,p}(Ω; E × F), ∀ a : DerivIndex n k,
      (Z.val a : EuclideanSpace ℝ (Fin n) → E × F) =ᵐ[domainMeasure n Ω]
        fun x => (X.val a x,Y.val a x) := by
  let L : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  let M : F →L[ℝ] E × F := ContinuousLinearMap.inr ℝ E F
  let P := VectorValued.mapCLM L X
  let Q := VectorValued.mapCLM M Y
  let Z := P+Q
  refine ⟨Z,?_⟩
  intro a
  have hAdd : VectorValued.coordinateCLM a Z =
      VectorValued.coordinateCLM a P+VectorValued.coordinateCLM a Q := by
    exact map_add (VectorValued.coordinateCLM a) P Q
  change (VectorValued.coordinateCLM a Z : EuclideanSpace ℝ (Fin n) → E × F) =ᵐ[domainMeasure n Ω] _
  rw [hAdd]
  filter_upwards [Lp.coeFn_add (VectorValued.coordinateCLM a P) (VectorValued.coordinateCLM a Q),
    VectorValued.mapCLM_apply_ae L X a,VectorValued.mapCLM_apply_ae M Y a] with x hx hp hq
  rw [hx]
  change P.val a x+Q.val a x = _
  rw [hp,hq]
  simp only [L,M,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add]

end WeightedCalderon.CriticalRegularity
