module

public import CoordinateLineBand

/-! Integrated position/state derivatives of the genuine curved capped flux.
The actual line segment is controlled by its two physical endpoint bounds.
The full state Jacobian is integrated by the real flux primitive, including
zero crossings; position derivatives use only first log-weight jets. Constants
precede every amplitude, original cap, direction and interval. No negative-test
energy, boundary oscillation or absolute zero-floor is asserted.
Reuse attributed actual compact geometry, product calculus and real FTC.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_chart_joint_derivative_line_integral_bound
    {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (weight : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContDiff ℝ ∞ weight)
    (hwc : HasCompactSupport weight) (p N : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L : ℝ,0<μ → μ≤N → 0<ε → 1≤L →
      ∀ y∈K,∀ z : EuclideanSpace ℝ (Fin n),∀ k : Fin n,∀ a b : ℝ,a≤b →
      ‖chartGradientMap E y (z+a • EuclideanSpace.single k 1)‖≤μ →
      ‖chartGradientMap E y (z+b • EuclideanSpace.single k 1)‖≤μ →
      ∀ v w : EuclideanSpace ℝ (Fin n),
      (∫ t in a..b,‖fderiv ℝ (cappedUnshiftedChartFlux E p ε L weight)
        (y,z+t • EuclideanSpace.single k 1) (v,w)‖)≤
        C*((ε+μ^2)^((p-2)/2))*μ*((b-a)*‖v‖+‖w‖) := by
  obtain ⟨Cp,hCp,hPos⟩ := exists_actual_capped_chart_global_position_bound
    E hE hEi K hK hKt weight hw p N hp
  obtain ⟨Cs,hCs,hState⟩ := exists_actual_capped_chart_tensor_line_integral_bound
    E (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt
    weight hw.continuous hwc p N hp
  let C : ℝ := Cp+Cs
  have hC : 0<C := add_pos hCp hCs
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμN hε hL y hy z k a b hab ha hb v w
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  let J := cappedUnshiftedChartFlux E p ε L weight
  let T := fun t : ℝ => cappedChartStateTensor E p ε L weight y (z+t • e)
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  have hLpos : 0<L := one_pos.trans_le hL
  have hc : Continuous (fun t : ℝ => (y,z+t • e)) :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hJ : ContDiffOn ℝ 1 J (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (fun _ => 0)
      ((cappedRegularizedFlux_contDiff p 1 ε L hε hLpos).of_le (by simp))
      contDiff_const (fun x => Real.exp (weight x)) (hw.exp.of_le (by simp))
  have hJD : ContinuousOn (fderiv ℝ J)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    hJ.continuousOn_fderiv_of_isOpen (E.open_target.prod isOpen_univ) (by simp)
  have hD : Continuous (fun t : ℝ => fderiv ℝ J (y,z+t • e)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hJD.continuousAt ((E.open_target.prod isOpen_univ).mem_nhds
      ⟨hKt hy,mem_univ _⟩)).comp hc.continuousAt
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q => J (y,q)
  have hF : ContDiff ℝ 1 F := by
    let M := chartGradientMap E y
    let S : ℝ := Real.exp (weight (E.symm y))*inverseChartJacobianWeight E y
    have hh : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) =>
        S • M.adjoint (cappedRegularizedFlux p 1 ε L (M q))) :=
      ((M.adjoint.contDiff.comp
        ((cappedRegularizedFlux_contDiff p 1 ε L hε hLpos).comp M.contDiff)).const_smul S).of_le (by simp)
    simpa only [F,J,M,S,cappedUnshiftedChartFlux,chartDatumFlux,chartFlux,pullbackFlux,
      add_zero,smul_smul] using! hh
  have hT : Continuous T := by
    have hh := (hF.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => z+t • e))
    convert hh using 1
    funext t
    exact (hasFDerivAt_capped_chart_fixed_position E p ε L hε hLpos weight y (z+t • e)).fderiv.symm
  have hN : Continuous (fun t : ℝ => ‖fderiv ℝ J (y,z+t • e) (v,w)‖) :=
    (hD.clm_apply continuous_const).norm
  have hR : Continuous (fun t : ℝ => Cp*σ*μ*‖v‖+‖T t‖*‖w‖) :=
    continuous_const.add (hT.norm.mul continuous_const)
  have hpoint (t : ℝ) (ht : t∈Icc a b) :
      ‖fderiv ℝ J (y,z+t • e) (v,w)‖≤Cp*σ*μ*‖v‖+‖T t‖*‖w‖ := by
    have hband := norm_coordinate_line_le_of_endpoints (chartGradientMap E y) z k a b μ hab ha hb t ht
    have hsplit : fderiv ℝ J (y,z+t • e) (v,w)=
        fderiv ℝ J (y,z+t • e) (v,0)+fderiv ℝ J (y,z+t • e) (0,w) := by
      rw [←map_add]
      congr 1
      simp only [Prod.mk_add_mk,add_zero,zero_add]
    rw [hsplit,capped_chart_joint_state_derivative E hE hEi p ε L hε hLpos
      weight hw y (z+t • e) w (hKt hy)]
    exact (norm_add_le _ _).trans
      (add_le_add (hPos μ ε L hμ hμN hε hL y hy (z+t • e) hband v)
        ((T t).le_opNorm w))
  have hI := intervalIntegral.integral_mono_on (μ := volume) hab
    (hN.intervalIntegrable a b) (hR.intervalIntegrable a b) hpoint
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const] at hI
  · have hS := hState μ ε L hμ hμN hε hL y hy z k a b hab ha hb
    have hS' := mul_le_mul_of_nonneg_right hS (norm_nonneg w)
    have hbound : (b-a)*(Cp*σ*μ*‖v‖)+(Cs*σ*μ)*‖w‖≤
        C*σ*μ*((b-a)*‖v‖+‖w‖) := by
      dsimp only [C]
      nlinarith only [mul_nonneg (mul_nonneg hCs.le (mul_nonneg hσ.le hμ.le))
          (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg v)),
        mul_nonneg (mul_nonneg hCp.le (mul_nonneg hσ.le hμ.le)) (norm_nonneg w)]
    have hi' : (∫ t in a..b,‖fderiv ℝ J (y,z+t • e) (v,w)‖)≤
        (b-a)*(Cp*σ*μ*‖v‖)+(Cs*σ*μ)*‖w‖ := by
      simp only [smul_eq_mul] at hI
      exact hI.trans (add_le_add le_rfl hS')
    exact hi'.trans hbound
  · exact continuous_const.intervalIntegrable a b
  · exact (hT.norm.mul continuous_const).intervalIntegrable a b

end WeightedCalderon.CriticalRegularity
