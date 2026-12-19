module
public import CappedWideReferenceStructure
public import NativeCappedStripReferenceCore
public import NativeWindowCoordinates

/-! Actual wide-reference strip primitives retain the literal lower-tail height.
Both original Piola integrands are bounded at the ORIGINAL sigma(mu), and
their real interval integrals are then estimated. Native P/R/T graphs are
the genuinely constructed SAME graphs, with actual window/cutoff rows.
The interval annulus is explicit at this auxiliary interface; the large
source-datum constructor supplies it separately. No closure is asserted.
Author: Codex AI; actual native graph and Bochner
calculus reused with attribution from imported sources. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_wide_reference_interval_primitive_bounds {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hr : ContDiff ℝ 1 r)
    (p theta D B : ℝ) (hp : 1 < p)
    (htheta : 0 < theta) (hthetaD : theta ≤ D) (hD : 1 ≤ D) :
    ∃ CP CR : ℝ,0 < CP ∧ 0 < CR ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ y ∈ K,∀ j : Fin n,∀ N lo k : ℝ,lo ≤ k →
      (∀ t ∈ Icc lo k,
        theta*μ ≤ ‖chartGradientMap E y (r y+t • EuclideanSpace.single j 1)‖ ∧
        ‖chartGradientMap E y (r y+t • EuclideanSpace.single j 1)‖ ≤ D*μ) →
      (∀ i : Fin n,|∫ t in k..min (max N lo) k,
        cappedUnshiftedChartFlux E p ε L b (y,r y+t • EuclideanSpace.single j 1) i| ≤
          CP*((ε+μ^2)^((p-2)/2))*μ*(k-min (max N lo) k)) ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        ‖∫ t in k..min (max N lo) k,
          fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
            (yy,r yy+t • EuclideanSpace.single j 1)) y v‖ ≤
          CR*((ε+μ^2)^((p-2)/2))*(μ+1)*(k-min (max N lo) k)*‖v‖) := by
  obtain ⟨CP,hCP,hBulk⟩ := exists_actual_capped_chart_wide_normalized_bulk_bounds
    E hE hEi K hK hKt b hb p D B hp hD
  obtain ⟨CR,hCR,hPosition⟩ := exists_actual_capped_wide_reference_position_bound
    E hE hEi K hK hKt b hb hbc r hr p theta D B hp htheta hthetaD hD
  refine ⟨CP,CR,hCP,hCR,?_⟩
  intro μ ε L hμ hμB hε hL y hy j N lo k hlok hband
  let a0 := min (max N lo) k
  have hloa : lo ≤ a0 := le_min (le_max_right _ _) hlok
  have hak : a0 ≤ k := min_le_right _ _
  have htI (t : ℝ) (ht : t ∈ Ioc (min k a0) (max k a0)) : t ∈ Icc lo k := by
    have hm : t ∈ uIcc k a0 := ⟨ht.1.le,ht.2⟩
    rw [uIcc_comm,uIcc_of_le hak] at hm
    exact ⟨hloa.trans hm.1,hm.2⟩
  constructor
  · intro i
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := k) (b := a0) (C := CP*((ε+μ^2)^((p-2)/2))*μ)
      (f := fun t : ℝ => cappedUnshiftedChartFlux E p ε L b
        (y,r y+t • EuclideanSpace.single j 1) i)
      (fun t ht => by
        simpa only [Real.norm_eq_abs] using
          (hBulk μ ε L hμ hμB hε hL y hy (r y+t • EuclideanSpace.single j 1)
            (hband t (htI t ht)).2).1 i)
    rw [abs_of_nonpos (sub_nonpos.mpr hak),neg_sub] at hh
    simpa only [Real.norm_eq_abs] using hh
  · intro v
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := k) (b := a0) (C := CR*((ε+μ^2)^((p-2)/2))*(μ+1)*‖v‖)
      (f := fun t : ℝ => fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
        (yy,r yy+t • EuclideanSpace.single j 1)) y v)
      (fun t ht => hPosition μ ε L hμ hμB hε hL y hy j t
        (hband t (htI t ht)).1 (hband t (htI t ht)).2 v)
    rw [abs_of_nonpos (sub_nonpos.mpr hak),neg_sub] at hh
    nlinarith only [hh]

end WeightedCalderon.CriticalRegularity
