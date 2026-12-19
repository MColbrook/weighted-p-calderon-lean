module

public import CappedChartPositionDerivative
public import CappedRelativeFluxScale

/-! Actual all-state position-derivative budget, including the zero level. Compact first jets and genuine inverse geometry are selected before every amplitude/cap/state. The true possibly large capped tensor is multiplied by the actual state size; inverse geometry and the exact rho*norm(q)=norm(cappedFlux(q)) identity cancel this factor. The existing all-p scale-linear flux bound then gives C*sigma*mu, WITHOUT an attained lower annulus. Only first derivatives of logWeight enter. No absolute tensor bound at zero, gradient certificate or boundary regularity is inferred. Reuse attributed actual product/adjoint calculus, compact jets, rational relative tensor and flux bounds. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter TopologicalSpace SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped NNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_global_position_bound {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (p N : ℝ) (hp : 1 < p) :
    ∃ C : ℝ,0 < C ∧ ∀ μ ε L : ℝ,0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ y ∈ K,∀ z : EuclideanSpace ℝ (Fin n),
        ‖chartGradientMap E y z‖ ≤ μ →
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
  let B : ℝ := BM+BS+BR+1
  let pmax : ℝ := max 1 (p-1)
  have hpmax : 0<pmax := one_pos.trans_le (le_max_left _ _)
  have hB : 0<B := by dsimp only [B];linarith
  have hBM : BM≤B := by dsimp only [B];linarith
  have hBS' : BS≤B := by dsimp only [B];linarith
  have hBR' : BR≤B := by dsimp only [B];linarith
  let C : ℝ := 1+(2*B^2+B^4*pmax)*Cf
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμN hε hL y hy z hhigh v
  let q := chartGradientMap E y z
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  let ρ : ℝ := cappedGradientBase ε L q ^ ((p-2)/2)
  let F0 : ℝ := ‖cappedRegularizedFlux p 1 ε L q‖
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  have hLp : 0<L := one_pos.trans_le hL
  have hρ : 0<ρ := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hLp q) _
  have hJ := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hLp q
  have hFsize : F0≤Cf*σ*μ := hflux μ ε L hμ hμN hε hL q hhigh
  have hTnorm : ‖cappedRegularizedTensor p 1 ε L q‖≤ρ*pmax := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hρ.le hpmax.le)
    intro a
    simpa only [one_mul] using capped_tensor_apply_relative_norm_le p 1 ε L hp (by norm_num) hε hLp q a
  have hz : ‖z‖≤B*‖q‖ :=
    (hRange y hy z).trans (mul_le_mul_of_nonneg_right hBR' (norm_nonneg _))
  have hF0 : F0=ρ*‖q‖ := by
    simp only [F0,cappedRegularizedFlux,one_mul,norm_smul,Real.norm_eq_abs]
    change |ρ| * ‖q‖=ρ*‖q‖
    rw [abs_of_pos hρ]
  have hSy := (hS.contDiffAt (E.open_target.mem_nhds (hKt hy))).differentiableAt (by simp)
  have hn := norm_fderiv_weighted_adjoint_flux_position_le
    (cappedChartWeight E b) (chartGradientMap E) (cappedRegularizedFlux p 1 ε L)
    y z v hSy (hM.differentiable_one y) hJ.differentiableAt
    B F0 (ρ*pmax) hB.le (norm_nonneg _) (mul_nonneg hρ.le hpmax.le)
    ((hSb y hy).1.trans hBS') ((hSb y hy).2.trans hBS')
    ((hMb y hy).1.trans hBM) ((hMb y hy).2.trans hBM) le_rfl
    (by rw [hJ.fderiv];exact hTnorm)
  have hd := fderiv_weighted_adjoint_flux_position (cappedChartWeight E b) (chartGradientMap E)
    (cappedRegularizedFlux p 1 ε L) y z v hSy (hM.differentiable_one y) hJ.differentiableAt
  rw [hJ.fderiv] at hd
  have heq : fderiv ℝ (cappedUnshiftedChartFlux E p ε L b) (y,z) (v,0)=
      fderiv ℝ (fun x => cappedChartWeight E b x • (chartGradientMap E x).adjoint
        (cappedRegularizedFlux p 1 ε L (chartGradientMap E x z))) y v := by
    rw [capped_chart_joint_position_derivative E hE hEi p ε L hε hLp b hb y z v (hKt hy)]
    exact hd.symm
  have hzd := mul_le_mul_of_nonneg_left hz (by positivity : 0≤B^3*(ρ*pmax))
  have hCross : B^3*(ρ*pmax)*‖z‖≤B^4*pmax*F0 := by
    rw [hF0]
    nlinarith only [hzd]
  have hi : 2*B^2*F0+B^3*(ρ*pmax)*‖z‖≤(2*B^2+B^4*pmax)*F0 := by
    nlinarith only [hCross]
  have hScale := mul_le_mul_of_nonneg_left hFsize (by positivity : 0≤2*B^2+B^4*pmax)
  have hi' : 2*B^2*F0+B^3*(ρ*pmax)*‖z‖≤(2*B^2+B^4*pmax)*Cf*σ*μ :=
    hi.trans (hScale.trans_eq (by ring))
  have hiC : (2*B^2+B^4*pmax)*Cf*σ*μ≤C*σ*μ := by
    dsimp only [C]
    nlinarith only [mul_nonneg hσ.le hμ.le]
  rw [heq]
  exact hn.trans (mul_le_mul_of_nonneg_right (hi'.trans hiC) (norm_nonneg v))

end WeightedCalderon.CriticalRegularity
