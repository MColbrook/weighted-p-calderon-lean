module

public import CappedTangentReferenceComponent
public import CappedRelativeFluxScale

/-! True all-state capped chart flux and spatial rows at the source scale.
Actual compact chart/weight C1 jets and the proved singular/degenerate
flux growth construct ONE C before original caps, amplitude and state.
Only the true physical upper amplitude is used; no positive annulus or
global absolute tensor bound is asserted at zero. The spatial row keeps
only the first log-weight derivative in the numerical outside budget.
These literal raw source bounds supply both remaining bulk terms of the
normal lower-strip estimate. No flux/load bound certificate is assumed.
Codex AI; attributed real capped relative growth,
actual weighted Piola/adjoint calculus and compact C1 jets.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_normalized_bulk_bounds
    {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (p B : ℝ) (hp : 1 < p) :
    ∃ C : ℝ,0 < C ∧ ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ y ∈ K,∀ z : EuclideanSpace ℝ (Fin n),‖chartGradientMap E y z‖ ≤ μ →
        (∀ i : Fin n,|cappedUnshiftedChartFlux E p ε L b (y,z) i| ≤
          C*((ε+μ^2)^((p-2)/2))*μ) ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)‖ ≤
            C*((ε+μ^2)^((p-2)/2))*μ*‖v‖ := by
  obtain ⟨CF,hCF,hFlux⟩ := exists_uniform_capped_flux_relative_scale_bound
    (E := EuclideanSpace ℝ (Fin n)) p B hp
  obtain ⟨CP,hCP,hPos⟩ := exists_actual_capped_chart_weighted_position_bound
    E hE hEi K hK hKt b hb p hp
  have hM := contDiff_chartGradientMap E hE (hEi.of_le (by norm_num))
  obtain ⟨BM,hBM,hMb⟩ := exists_actual_compact_C1_jet_bound K E.target hK E.open_target hKt
    (chartGradientMap E) hM.contDiffOn
  have hW := contDiffOn_cappedChartWeight E (hE.of_le (by norm_num)) hEi b
    (hb.of_le (by simp))
  obtain ⟨BW,hBW,hWb⟩ := exists_actual_compact_C1_jet_bound K E.target hK E.open_target hKt
    (cappedChartWeight E b) hW
  let C := BW*BM*CF+CP*CF+1
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμB hε hL y hy z hz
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
    simpa only [Real.norm_eq_abs] using (hWb y hy).1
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
    have hh := hPos ε L hε hLp y hy z v
    have hg := hf
    rw [hfnorm] at hg
    have hm := mul_le_mul_of_nonneg_left hg hCP.le
    have hv := mul_le_mul_of_nonneg_right hm (norm_nonneg v)
    have hn := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCpos (mul_nonneg hσ.le hμ.le)) (norm_nonneg v)
    change ‖fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)‖ ≤ _
    nlinarith only [hh,hv,hn]

end WeightedCalderon.CriticalRegularity
