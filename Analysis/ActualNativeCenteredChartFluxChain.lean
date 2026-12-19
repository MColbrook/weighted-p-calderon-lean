module
public import ActualLocalNativePositionFluxChain
public import ActualSmoothCenteredChartFlux
public import ActualNativePositionField
/-! The actual centered chart flux has genuine local H1 rows and its full
position/state weak chain rule on any compact attained joint range.
The position Sobolev graph, zero-preserving global extension and bounded
Jacobian are ALL constructed; the caller supplies only actual H2 and the
local attained-range fact. True volume density and original chart retained.
PDEAtlas/OpenAICalderon/Mathlib proofs attributed in imports; Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

theorem exists_actual_native_H1_centered_chart_flux_on_compact_range {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (J g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ ∞ J) (hg : ContDiff ℝ ∞ g)
    (W : WkpSpaceOn n 2 2 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKO : K ⊆ E.target ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (hRange : ∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∈ K) :
    ∃ Q : Fin n → WkpSpaceOn n 1 2 (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∀ᵐ x ∂domainMeasure n Ω,x ∈ S → ∀ i,
        wkpBaseCoordinateCLM (Q i) x =
          actualCenteredChartFlux E J g
            (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      ∀ᵐ x ∂domainMeasure n Ω,x ∈ S → ∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
          fderiv ℝ (actualCenteredChartFlux E J g)
            (x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (EuclideanSpace.single k 1,wkpGradientCLM (partialDerivCLM k W) x) i := by
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK1E : Prod.fst '' K ⊆ E.target := by
    rintro y ⟨yz,hy,rfl⟩
    exact (hKO hy).1
  obtain ⟨V,X,hV,hKV,hVE,hXB,hXD⟩ :=
    exists_actual_native_position_field_near_compact (Ω := Ω) hK1 E.open_target hK1E
  have hPosition : ∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      X.val (baseIndex n 1) x = x ∧ ∀ k : Fin n,
        X.val (singleDerivIndex n k) x = EuclideanSpace.single k 1 := by
    filter_upwards [hXB,hXD,hRange] with x hb hd hr
    intro hs
    have hxV : x ∈ V := hKV ⟨(x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x),hr hs,rfl⟩
    exact ⟨hb hxV,hd hxV⟩
  have hRangeX : ∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      (X.val (baseIndex n 1) x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∈ K := by
    filter_upwards [hRange,hPosition] with x hr hp
    intro hs
    rw [(hp hs).1]
    exact hr hs
  obtain ⟨Q,hQ,hDQ⟩ := exists_actual_local_native_position_flux_chain
    (actualCenteredChartFlux E J g) (E.target ×ˢ Set.univ) K
    (E.open_target.prod isOpen_univ) hK hKO
    (actual_centered_chart_flux_joint_smooth_on_target E hE hEi J g hJ hg)
    (actual_centered_chart_flux_zero E J g 0) X W S hRangeX
  refine ⟨Q,?_,?_⟩
  · filter_upwards [hQ,hPosition] with x hx hp
    intro hs i
    simpa only [(hp hs).1] using hx hs i
  · filter_upwards [hDQ,hPosition] with x hx hp
    intro hs i k
    simpa only [(hp hs).1,(hp hs).2 k] using hx hs i k

end WeightedCalderon.CriticalRegularity
