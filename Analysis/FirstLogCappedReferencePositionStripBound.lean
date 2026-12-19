module

public import FirstLogCappedReferenceAnnularPositionBound
public import BoundaryReferenceStripBand

/-! FIRST-log common position primitive strip bound retaining the exact strip height. Both reference annulus bounds derived from actual centre-normal/datum/cotangent budgets and convexity. True composed position derivative integrated at fixed y with b/Db budget at E.symm(y) only; no outside coefficient bounds. Attributed CappedReferencePositionStripBound. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_reference_position_strip_bound
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)) (hr : ContDiff ℝ 1 r)
    (p B a c Cg D : ℝ) (hp : 1<p)
    (ha : 0<a) (hc : 0<c) (hCg : 0<Cg) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤a*c/2 →
      ∀ (y : EuclideanSpace ℝ (Fin n)),y∈K → |b (E.symm y)|≤J0 → ‖gradient b (E.symm y)‖≤J1 → ∀ j : Fin n,
      ∀ M0 : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n),
      ∀ N lo k : ℝ,
      c≤‖M0 (EuclideanSpace.single j 1)‖ →
      ‖chartGradientMap E y‖≤Cg → ‖r y‖≤δ*μ/(2*Cg) →
      ‖chartGradientMap E y-M0‖≤δ/(2*D) →
      a*μ≤lo → lo≤k → k≤D*μ →
      ‖chartGradientMap E y (r y+lo • EuclideanSpace.single j 1)‖≤μ →
      ‖chartGradientMap E y (r y+k • EuclideanSpace.single j 1)‖≤μ →
      ∀ v : EuclideanSpace ℝ (Fin n),
        ‖∫ t in k..min (max N lo) k,fderiv ℝ
          (fun yy => cappedUnshiftedChartFlux E p ε L b
            (yy,r yy+t • EuclideanSpace.single j 1)) y v‖≤
          C*((ε+μ^2)^((p-2)/2))*(μ+1)*(k-min (max N lo) k)*‖v‖ := by
  let θ := min (1 : ℝ) (a*c/2)
  have hθ : 0<θ := lt_min one_pos (by positivity)
  have hθ1 : θ≤1 := min_le_left _ _
  obtain ⟨C,hC,hpoint⟩ := exists_first_log_uniform_capped_reference_annular_position_bound
    E hE hEi K hK hKt J0 J1 hJ1 r hr p θ B hp hθ hθ1
  refine ⟨C,hC,?_⟩
  intro b hb μ ε L δ hμ hμB hε hL hδ hδsmall y hy hb0 hb1 j M0 N lo k
    hnormal hM hrval hdiff hlo hlok hk hqlo hqk v
  let a0 := min (max N lo) k
  have hloa : lo≤a0 := le_min (le_max_right _ _) hlok
  have hak : a0≤k := min_le_right _ _
  have hdiff' : ‖chartGradientMap E y-M0‖*‖(EuclideanSpace.single j 1 :
      EuclideanSpace ℝ (Fin n))‖≤δ/(2*D) := by
    simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using hdiff
  have hband := physical_reference_strip_band_of_explicit_budgets
    (chartGradientMap E y) M0 (r y) (EuclideanSpace.single j 1)
    a c Cg D μ δ lo k ha hc hCg hD hμ hδ hδsmall hnormal hM hrval hdiff'
      hlo hlok hk hqlo hqk
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := k) (b := a0)
    (C := C*((ε+μ^2)^((p-2)/2))*(μ+1)*‖v‖)
    (f := fun t : ℝ => fderiv ℝ
      (fun yy => cappedUnshiftedChartFlux E p ε L b
        (yy,r yy+t • EuclideanSpace.single j 1)) y v)
    (fun t ht => by
      have hm : t∈Set.Icc a0 k := by
        have hm : t∈Set.uIcc k a0 := ⟨ht.1.le,ht.2⟩
        rwa [Set.uIcc_comm,Set.uIcc_of_le hak] at hm
      have htk : t∈Set.Icc lo k := ⟨hloa.trans hm.1,hm.2⟩
      have hbnd := hband t htk
      apply hpoint b hb μ ε L hμ hμB hε hL y hy hb0 hb1 j t _ hbnd.2 v
      exact (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (a*c/2)) hμ.le).trans hbnd.1)
  rw [abs_of_nonpos (sub_nonpos.mpr hak),neg_sub] at hh
  nlinarith only [hh]

end WeightedCalderon.CriticalRegularity
