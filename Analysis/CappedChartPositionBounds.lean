module

public import CappedChartPositionDerivative
public import CappedRelativeFluxScale

/-! Regularization-uniform actual position-derivative budget in a chart.
One constant precedes every positive amplitude, epsilon/L and state in
the displayed TRUE physical-gradient annulus. Genuine compact C1 jets
of the weight and chart map, plus the inverse-adjoint range estimate,
discharge every geometric bound. The common constitutive scale and
linear amplitude are retained for all real p>1. Only first derivatives
of the logarithmic weight enter this estimate; no Hessian-weight or
unknown-state derivative bound is assumed. Boundary oscillation remains
a later application of this literal flux estimate.
Reuse attributed actual compact jets, rational capped relative tensor
and flux estimates, and genuine Frechet product calculus.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter TopologicalSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_relative_position_bound {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (p θ N : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C : ℝ,0 < C ∧ ∀ μ ε L : ℝ,0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ y ∈ K,∀ z : EuclideanSpace ℝ (Fin n),
        θ*μ ≤ ‖chartGradientMap E y z‖ → ‖chartGradientMap E y z‖ ≤ μ →
        ∀ v : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)‖≤
          C*((ε+μ^2)^((p-2)/2))*μ*‖v‖ := by
  have hM := contDiff_chartGradientMap E hE (hEi.of_le (by norm_num))
  have hS := contDiffOn_cappedChartWeight E (hE.of_le (by norm_num)) hEi b
    (hb.of_le (by simp))
  obtain ⟨BM,hBM,hMb⟩ := exists_actual_compact_C1_jet_bound K E.target hK E.open_target hKt
    (chartGradientMap E) hM.contDiffOn
  obtain ⟨BS,hBS,hSb⟩ := exists_actual_compact_C1_jet_bound K E.target hK E.open_target hKt
    (cappedChartWeight E b) hS
  obtain ⟨BR,hBR,hRange⟩ := exists_actual_compact_chart_gradient_range E
    (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt
  obtain ⟨Cf,hCf,hflux⟩ := exists_uniform_capped_flux_relative_scale_bound
    (E := EuclideanSpace ℝ (Fin n)) p N hp
  obtain ⟨α,Λ,hα,hΛ,hlevel⟩ := exists_uniform_normalized_capped_tensor_relative_level_bounds
    (E := EuclideanSpace ℝ (Fin n)) p θ N hp hθ hθ1
  let B : ℝ := BM+BS+BR+1
  have hB : 0 < B := by dsimp only [B];linarith
  have hBM : BM≤B := by dsimp only [B];linarith
  have hBS' : BS≤B := by dsimp only [B];linarith
  have hBR' : BR≤B := by dsimp only [B];linarith
  let C : ℝ := 1+2*B^2*Cf+B^4*Λ
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμN hε hL y hy z hlow hhigh v
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hJ := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hLp (chartGradientMap E y z)
  have hJ0 := hflux μ ε L hμ hμN hε hL (chartGradientMap E y z) hhigh
  have hT := (hlevel μ ε L hμ hμN hε hL (chartGradientMap E y z) hlow hhigh).1
  have hTnorm : ‖cappedRegularizedTensor p 1 ε L (chartGradientMap E y z)‖≤Λ*σ := by
    change ‖σ⁻¹ • cappedRegularizedTensor p 1 ε L (chartGradientMap E y z)‖≤Λ at hT
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ)] at hT
    have hh := mul_le_mul_of_nonneg_left hT hσ.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul,mul_comm σ Λ] using hh
  have hz : ‖z‖≤B*μ :=
    (hRange y hy z).trans (mul_le_mul hBR' hhigh (norm_nonneg _) hB.le)
  have hSy := (hS.contDiffAt (E.open_target.mem_nhds (hKt hy))).differentiableAt (by simp)
  have hn := norm_fderiv_weighted_adjoint_flux_position_le
    (cappedChartWeight E b) (chartGradientMap E) (cappedRegularizedFlux p 1 ε L)
    y z v hSy (hM.differentiable_one y) hJ.differentiableAt
    B (Cf*σ*μ) (Λ*σ) hB.le (by positivity) (mul_nonneg hΛ hσ.le)
    ((hSb y hy).1.trans hBS') ((hSb y hy).2.trans hBS')
    ((hMb y hy).1.trans hBM) ((hMb y hy).2.trans hBM) hJ0
    (by rw [hJ.fderiv];exact hTnorm)
  have hd := fderiv_weighted_adjoint_flux_position (cappedChartWeight E b) (chartGradientMap E)
    (cappedRegularizedFlux p 1 ε L) y z v hSy (hM.differentiable_one y) hJ.differentiableAt
  rw [hJ.fderiv] at hd
  have heq : fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)=
      fderiv ℝ (fun x => cappedChartWeight E b x • (chartGradientMap E x).adjoint
        (cappedRegularizedFlux p 1 ε L (chartGradientMap E x z))) y v := by
    rw [capped_chart_joint_position_derivative E hE hEi p ε L hε hLp b hb y z v (hKt hy)]
    exact hd.symm
  have hzd := mul_le_mul_of_nonneg_left hz (by positivity : 0≤B^3*(Λ*σ))
  have hi : 2*B^2*(Cf*σ*μ)+B^3*(Λ*σ)*‖z‖≤(2*B^2*Cf+B^4*Λ)*σ*μ := by
    nlinarith only [hzd]
  have hiC : (2*B^2*Cf+B^4*Λ)*σ*μ≤C*σ*μ := by
    dsimp only [C]
    nlinarith only [mul_nonneg hσ.le hμ.le]
  rw [heq]
  exact hn.trans (mul_le_mul_of_nonneg_right (hi.trans hiC) (norm_nonneg v))

end WeightedCalderon.CriticalRegularity
