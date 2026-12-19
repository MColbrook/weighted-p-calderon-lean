module

public import BoundaryTangentFluxComponent
public import CappedChartWeightedPositionBounds

/-! Actual scalar tangent component of the weighted curved reference flux.
The coordinate formula is proved from the genuine Piola adjoint definition.
Compact chart/log-weight jets construct its actual scalar weight bound.
The proved nearby-tangent physical flux estimate then yields a cap-uniform
delta^beta*sigma*mu bound on the LITERAL chart component. Actual datum,
center orthogonality, coefficient difference and state budgets remain displayed;
they are not replaced by a projected-component certificate.
Codex AI; pinned adjoint/Euclidean calculus attribution.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false

theorem cappedUnshiftedChartFlux_coordinate_eq_inner {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (p ε L : ℝ) (b : EuclideanSpace ℝ (Fin n)→ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cappedUnshiftedChartFlux E p ε L b (y,z) i=
      cappedChartWeight E b y*
        ⟪chartGradientMap E y (EuclideanSpace.single i 1),
          cappedRegularizedFlux p 1 ε L (chartGradientMap E y z)⟫_ℝ := by
  let M := chartGradientMap E y
  let J := cappedRegularizedFlux p 1 ε L (M z)
  have hi : (M.adjoint J) i=⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)),M.adjoint J⟫_ℝ := by
    simp [EuclideanSpace.single,PiLp.inner_apply]
  have heq : cappedUnshiftedChartFlux E p ε L b (y,z)=cappedChartWeight E b y • M.adjoint J := by
    simp only [cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,add_zero,
      smul_smul,cappedChartWeight,M,J]
  rw [heq]
  change cappedChartWeight E b y*(M.adjoint J) i=_
  rw [hi,ContinuousLinearMap.adjoint_inner_right]

theorem exists_actual_capped_tangent_reference_component_bound
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b)
    (p B Cg D : ℝ) (hp : 1<p) (hCg : 0<Cg) (hD : 0<D) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L δ : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      0≤δ → δ≤1 →
      ∀ y∈K,∀ (M0 : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n))
        (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (s : ℝ),
      ‖chartGradientMap E y‖≤Cg → ‖M0‖≤Cg →
      ⟪M0 (EuclideanSpace.single i 1),M0 (EuclideanSpace.single j 1)⟫_ℝ=0 →
      |s|≤D*μ → ‖r‖≤δ*μ/(2*Cg) → ‖chartGradientMap E y-M0‖≤δ/(2*D) →
      ‖chartGradientMap E y (r+s • EuclideanSpace.single j 1)‖≤μ →
        |cappedUnshiftedChartFlux E p ε L b (y,r+s • EuclideanSpace.single j 1) i|≤
          C*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ := by
  obtain ⟨Cp,hCp,hpoint⟩ :=
    exists_uniform_nearby_tangent_capped_flux_component_bound
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))
      p B Cg D hp hCg hD
  have hS := contDiffOn_cappedChartWeight E (hE.of_le (by norm_num)) hEi b
    (hb.of_le (by simp))
  obtain ⟨BW,hBW,hWeight⟩ := exists_actual_compact_C1_jet_bound K E.target
    hK E.open_target hKt (cappedChartWeight E b) hS
  refine ⟨BW*Cp,mul_pos hBW hCp,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδ1 y hy M0 r i j s hM hM0 horth hs hr hdiff hq
  have hui : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))‖≤1 := by
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,le_refl]
  have hwj : ‖(EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))‖≤1 := by
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,le_refl]
  have hpnt := hpoint μ ε L δ hμ hμB hε hL hδ hδ1
    (chartGradientMap E y) M0 r (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      s hui hwj hM hM0 horth hs hr hdiff hq
  have hW : |cappedChartWeight E b y|≤BW := by
    simpa only [Real.norm_eq_abs] using (hWeight y hy).1
  rw [cappedUnshiftedChartFlux_coordinate_eq_inner,abs_mul]
  have hh := mul_le_mul hW hpnt (abs_nonneg _) hBW.le
  nlinarith only [hh]

end WeightedCalderon.CriticalRegularity
