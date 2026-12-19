module
public import ShiftedChartWeakFlux
public import ActualLocalChartFluxTransport
public import PDE.DistributionTheory.TestFunction.SupportBuffer
public import PDE.Elliptic.Regularity.Quasilinear.Boundary.Chart.LocalRegularity
/-! Local-all-H10 adaptation of the attributed genuine shifted chart H2 proof: the original equation is required only for tests with actual base support in the chart source. All transported localized tests have that support by the proved actual indicator identity. Native graph/Piola/coercivity/normal recovery and all estimates are retained. Codex AI; PDEAtlas Apache-2.0 immutable5667695a5658fd715b2b0066e961f33fe056b258 and project ShiftedChartH2 attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.DifferenceQuotient
open SobolevSpace.WeakChangeOfVariables SobolevSpace.GraphSpace.BoundaryRegularity
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [Fact (0 < n)] {Ω : Set (ℝ^n)}

theorem exists_actual_local_shifted_H2_chartCutoff_of_weakEquation
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (hE : ContDiff ℝ 2 (fun x ↦ hΩ.chart a x))
    (hSymm : ContDiff ℝ 2 (fun y ↦ (hΩ.chart a).symm y))
    (J g : ℝ^n → ℝ^n) (hJ : Differentiable ℝ J) (hg : ContDiff ℝ 1 g)
    (C L : ℝ≥0) (hC : LipschitzWith C J) (hL : LipschitzWith L (fderiv ℝ J))
    (θ : ℝ) (hθ : 0 < θ) (hmono : ∀ z w,θ*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (η : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hηtarget : tsupport η.toFun ⊆ (hΩ.chart a).target)
    (hηbound : ∀ y ∈ HalfSpace.upper n, |η.toFun y| ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : H¹₀(Ω))
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω),
    (∀ᵐ x ∂domainMeasure n Ω,
      J (WithLp.toLp 2 (fun i ↦ derivCoordCLM i u x)+g x)-J (g x) =
        WithLp.toLp 2 (fun i ↦ q i x)) →
    (∀ v : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i, ⟪q i, derivCoordCLM i v⟫) = ⟪f, baseCoordCLM v⟫) →
    ∃ V : W^{2,2}(HalfSpace.upper n),
      lowerOrderCLM (k := 1) (m := 2) (by omega) V ∈
        (h10SubmoduleOn (n := n) (Ω := HalfSpace.upper n)).toSubmodule ∧
      ((V.val (baseIndex n 2) : ℝ^n → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n)]
          fun y ↦ η.toFun y * baseCoordCLM u ((hΩ.chart a).symm y)) ∧
      ‖V‖ ≤ M * (‖u‖ + ‖f‖) := by
  obtain ⟨ρ, χ, hρ, hχtarget, hχηnhds, hbuffer, _⟩ :=
    _root_.TestFunction.exists_eq_one_on_compact_with_buffer
      (hΩ.chart a).open_target η.hasCompactSupport hηtarget
  obtain ⟨κ, hκtarget, _, hκχnhds, hκrange⟩ := _root_.TestFunction.exists_eq_one_on_compact
    (hΩ.chart a).open_target χ.hasCompactSupport hχtarget
  obtain ⟨σ, _, hσκ, _, _⟩ := _root_.TestFunction.exists_eq_one_on_compact
    (hΩ.chart a).open_target κ.hasCompactSupport hκtarget
  obtain ⟨β, hβ, K, D, hβmono, hvariation⟩ :=
    exists_extendedShiftedChartFlux_bounds (hΩ.chart a) hE hSymm κ σ
      hκrange hκtarget hσκ J g hJ hg C L hC hL θ hθ hmono
  let B := extendedShiftedChartFlux (hΩ.chart a) J g κ σ β
  obtain ⟨L, hηLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport η.hasCompactSupport
    (show ContDiff ℝ 1 η.toFun from η.contDiff.of_le (by simp)) (by norm_num)
  obtain ⟨C₀, hC₀, hload⟩ := PDE.Elliptic.Regularity.Boundary.exists_chartLoad_extension hΩ a
  let P := localizedHalfSpacePullbackCLM hΩ.isOpen.measurableSet
    (hΩ.chart_contDiff a) (hΩ.chart_symm_contDiff a)
    (hΩ.chart_target_bounded a) (hΩ.chart_mem_iff_upper a) κ hκtarget
  let H := 1 + n * ((D : ℝ) * n)
  have hH : 0 ≤ H := by positivity
  let M := localizedH2EstimateConstant β K D L η
  have hM : 0 ≤ M := localizedH2EstimateConstant_nonneg hβ K D L η
  refine ⟨M * (C₀ + H * ‖P‖), mul_nonneg hM (add_nonneg hC₀ (mul_nonneg hH P.opNorm_nonneg)),
    fun u q f hq hweak ↦ ?_⟩
  let U := P u
  let dU := Lp.euclideanTuple (fun i ↦ derivCoordCLM i U)
  have hstate (y z w : ℝ^n) : ‖B y w - B y z‖ ≤ D * ‖w - z‖ := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, zero_add] using
      hvariation y y z w
  have hmem := memLp_extendedShiftedChartFlux (hΩ.chart a) hE hSymm J g hC.continuous hg
    κ σ β D hstate (Lp.memLp dU)
  let Qv := hmem.toLp (fun y ↦ B y (dU y))
  let Q (i : Fin n) : DerivLp n 2 (HalfSpace.upper n) :=
    (EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ).compLpL 2 _ Qv
  have hQv : (Qv : ℝ^n → ℝ^n) =ᵐ[domainMeasure n (HalfSpace.upper n)]
      fun y ↦ B y (dU y) := hmem.coeFn_toLp
  have hQcoords : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      ∀ i : Fin n, Q i y = Qv y i :=
    ae_all_iff.mpr fun i ↦ (EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ).coeFn_compLpL Qv
  have hrep : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      B y (dU y) = Lp.euclideanTuple Q y := by
    rw [show Lp.euclideanTuple Q = Qv from Lp.euclideanTuple_coordinates Qv]
    exact hQv.symm
  have hcoreFlux := extendedShiftedChartFlux_localizedPullback_ae_on_core
    hΩ a J g κ σ hκtarget hσκ β u q hq hκχnhds
  have hQ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ tsupport χ.toFun →
      ∀ i : Fin n, Q i y =
        (piolaTransform (hΩ.chart a) (fun x ↦ WithLp.toLp 2 (fun j ↦ q j x)) y) i := by
    filter_upwards [hQcoords, hQv, hcoreFlux] with y hc hv hf hy i
    rw [hc i, hv]
    exact congrArg (fun z : ℝ^n ↦ z i) (hf hy)
  obtain ⟨F, hFnorm, hF⟩ := hload f
  have hequation (v : H¹₀(HalfSpace.upper n)) :
      (∑ i, ⟪Q i, derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫) =
        ⟪F, baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫ :=
    PDE.Elliptic.Regularity.Boundary.actual_local_weakFlux_chartPullback_cutoff_identity hΩ a q f hweak χ hχtarget Q F hQ
      (hF.mono fun y hy hyχ ↦ hy (hχtarget hyχ)) v
  have hχη (y : ℝ^n) (hy : y ∈ tsupport η.toFun) : χ.toFun y = 1 :=
    (hχηnhds y hy).eq_of_nhds
  have htest (k : Fin n) (hk : k ≠ PDE.Common.lastIndex (n := n))
      (h : ℝ) (hh : 0 < h) (hhρ : h ≤ ρ) :
      (∑ i, ⟪Q i, derivCoordCLM i (localizedTangentialTest η k hk h U)⟫) =
        ⟪F, baseCoordCLM (localizedTangentialTest η k hk h U)⟫ := by
    have hfix := cutoffH10_localizedTangentialTest χ η k hk h hχη
      (fun y hy ↦ hbuffer y hy (coordinateStep k h) (by
        simpa only [norm_coordinateStep, abs_of_pos hh] using hhρ)) U
    simpa only [hfix] using hequation (localizedTangentialTest η k hk h U)
  have hdiv (φ : TestFunctionOn n (HalfSpace.upper n)) :
      (∑ i, ⟪Q i, derivCoordCLM i
        (cutoffH10 (HalfSpace.isOpen_upper n) η (testFunctionToH10 φ))⟫) =
      ⟪F, baseCoordCLM
        (cutoffH10 (HalfSpace.isOpen_upper n) η (testFunctionToH10 φ))⟫ := by
    simpa only [cutoffH10_cutoffH10_of_eq_one (HalfSpace.isOpen_upper n) χ η hχη] using
      hequation (cutoffH10 (HalfSpace.isOpen_upper n) η (testFunctionToH10 φ))
  obtain ⟨V, hV, hVnorm⟩ := exists_localized_H2_of_monotone_weakEquation B K D hβ
    (fun y _ z w ↦ hβmono y z w) (fun x _ y _ z w ↦ hvariation x y z w)
    η hηLip hηbound U Q F hrep hρ htest hdiv
  have hsum : ∑ i, ‖Q i‖ ≤ n * ((D * n) * ‖U‖) :=
    sum_norm_flux_coordinates_le_of_ae_le_gradient
      (U : H¹(HalfSpace.upper n)) Qv D (by
        filter_upwards [hQv] with y hy
        rw [hy]
        change ‖B y (dU y)‖ ≤ D * ‖dU y‖
        simpa only [B, extendedShiftedChartFlux_zero (hΩ.chart a) J g κ σ β y, sub_zero]
          using hstate y 0 (dU y))
  have hinput : ‖F‖ + ‖U‖ + ∑ i, ‖Q i‖ ≤ (C₀ + H * ‖P‖) * (‖u‖ + ‖f‖) := by
    have hHU : ‖U‖ + n * ((D * n) * ‖U‖) = H * ‖U‖ := by dsimp only [H]; ring
    linarith [mul_le_mul_of_nonneg_left (P.le_opNorm u) hH, mul_nonneg hC₀ (norm_nonneg u),
      mul_nonneg (mul_nonneg hH P.opNorm_nonneg) (norm_nonneg f)]
  have hnorm : ‖V‖ ≤ (M * (C₀ + H * ‖P‖)) * (‖u‖ + ‖f‖) :=
    hVnorm.trans ((mul_le_mul_of_nonneg_left hinput hM).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨V, lowerOrderCLM_mem_H10_of_base_ae V (cutoffH10 (HalfSpace.isOpen_upper n) η U)
    (by rw [hV]; exact .rfl), ?_, hnorm⟩
  rw [hV]
  exact baseCoord_cutoff_localizedHalfSpacePullbackCLM_ae hΩ a η κ hηtarget hκtarget
    (fun y hy ↦ (hκχnhds y (subset_tsupport χ.toFun
      (show χ.toFun y ≠ 0 by rw [hχη y hy]; norm_num))).eq_of_nhds) u

end WeightedCalderon.Extension
