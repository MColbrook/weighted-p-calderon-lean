module

public import CappedTangentReferenceComponent
public import FirstLogCompactChartWeightJet
public import FirstLogCappedChartWeightedPositionBounds
public import CappedRelativeFluxScale

/-! First-log uniform actual all-state flux/position bulk bound at original sigma. ONLY physical point b/Db budgets; zero-gradient case and singular p retained via true radial flux growth. No positive annulus or outside log estimate. Attributed CappedChartNormalizedBulkBounds; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_chart_normalized_bulk_bounds
    {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B : ℝ) (hp : 1 < p) :
    ∃ C : ℝ,0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ y ∈ K,|b (E.symm y)|≤J0 → ‖gradient b (E.symm y)‖≤J1 →
      ∀ z : EuclideanSpace ℝ (Fin n),‖chartGradientMap E y z‖ ≤ μ →
        (∀ i : Fin n,|cappedUnshiftedChartFlux E p ε L b (y,z) i| ≤
          C*((ε+μ^2)^((p-2)/2))*μ) ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)‖ ≤
            C*((ε+μ^2)^((p-2)/2))*μ*‖v‖ := by
  obtain ⟨CF,hCF,hFlux⟩ := exists_uniform_capped_flux_relative_scale_bound
    (E := EuclideanSpace ℝ (Fin n)) p B hp
  obtain ⟨CP,hCP,hPos⟩ := exists_first_log_uniform_capped_chart_weighted_position_bound
    E hE hEi K hK hKt J0 J1 hJ1 p hp
  have hM := contDiff_chartGradientMap E hE (hEi.of_le (by norm_num))
  obtain ⟨BM,hBM,hMb⟩ := exists_actual_compact_C1_jet_bound K E.target hK E.open_target hKt
    (chartGradientMap E) hM.contDiffOn
  obtain ⟨BW,hBW,hWb⟩ := exists_first_log_compact_chart_weight_jet_bound E
    (hE.of_le (by norm_num)) hEi K hK hKt J0 J1 hJ1
  let C := BW*BM*CF+CP*CF+1
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro b hb μ ε L hμ hμB hε hL y hy hb0 hb1 z hz
  have hLp : 0 < L := one_pos.trans_le hL
  let σ := (ε+μ^2)^((p-2)/2)
  let q := chartGradientMap E y z
  let ρ := cappedGradientBase ε L q^((p-2)/2)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hLp q) _
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have hf := hFlux μ ε L hμ hμB hε hL q hz
  have hfnorm : ‖cappedRegularizedFlux p 1 ε L q‖=ρ*‖q‖ := by
    simp only [cappedRegularizedFlux,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,ρ]
  have hWeight : |cappedChartWeight E b y| ≤ BW := by
    simpa only [Real.norm_eq_abs] using (hWb b (hb.of_le (by simp)) y hy hb0 hb1).1
  have hMap : ‖chartGradientMap E y‖ ≤ BM := (hMb y hy).1
  have hCflux : BW*BM*CF ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hCP.le hCF.le]
  have hCpos : CP*CF ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg (mul_nonneg hBW.le hBM.le) hCF.le]
  constructor
  · intro i
    have hMi : ‖chartGradientMap E y (EuclideanSpace.single i 1)‖ ≤ BM := by
      have hh := (chartGradientMap E y).le_opNorm (EuclideanSpace.single i 1)
      have hh' : ‖chartGradientMap E y (EuclideanSpace.single i 1)‖ ≤ ‖chartGradientMap E y‖ := by
        simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using hh
      exact hh'.trans hMap
    have hInner := (abs_real_inner_le_norm
      (chartGradientMap E y (EuclideanSpace.single i 1)) (cappedRegularizedFlux p 1 ε L q)).trans
      (mul_le_mul hMi hf (norm_nonneg _) hBM.le)
    rw [cappedUnshiftedChartFlux_coordinate_eq_inner,abs_mul]
    have hh := mul_le_mul hWeight hInner (abs_nonneg _) hBW.le
    have hn := mul_le_mul_of_nonneg_right hCflux (mul_nonneg hσ.le hμ.le)
    nlinarith only [hh,hn]
  · intro v
    have hh := hPos b hb ε L hε hLp y hy hb0 hb1 z v
    have hg := hf
    rw [hfnorm] at hg
    have hm := mul_le_mul_of_nonneg_left hg hCP.le
    have hv := mul_le_mul_of_nonneg_right hm (norm_nonneg v)
    have hn := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCpos (mul_nonneg hσ.le hμ.le)) (norm_nonneg v)
    change ‖fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)‖ ≤ _
    nlinarith only [hh,hv,hn]

end WeightedCalderon.CriticalRegularity
