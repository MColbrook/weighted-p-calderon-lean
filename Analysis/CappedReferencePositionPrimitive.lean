module

public import NormalReferencePrimitive

/-! Regularization-uniform integral of the true curved normal-reference position
derivative. The reference tangent field is genuinely C1 and its compact jet
budget is constructed. Exact composition identifies BOTH position and state
terms; the full state Jacobian is integrated across zero by the actual flux
primitive. Constants precede the amplitude, caps, direction and interval.
This is not yet a weak negative-test energy or closure regularity result.
Reuse attributed actual chart C1 calculus, compact jets and integral bounds.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem contDiffOn_cappedUnshiftedChartFlux {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0<ε) (hL : 0<L)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiffOn ℝ 1 (cappedUnshiftedChartFlux E p ε L b)
      (E.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
  contDiffOn_chartDatumFlux E hE hEi (cappedRegularizedFlux p 1 ε L) (fun _ => 0)
    ((cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp))
    contDiff_const (fun x => Real.exp (b x)) (hb.exp.of_le (by simp))

theorem exists_actual_capped_normal_reference_position_integral_bound
    {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (weight : EuclideanSpace ℝ (Fin n)→ℝ) (hw : ContDiff ℝ ∞ weight)
    (hwc : HasCompactSupport weight)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)) (hr : ContDiff ℝ 1 r)
    (p N : ℝ) (hp : 1<p) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L : ℝ,0<μ → μ≤N → 0<ε → 1≤L →
      ∀ y∈K,∀ k : Fin n,∀ a b : ℝ,a≤b →
      ‖chartGradientMap E y (r y+a • EuclideanSpace.single k 1)‖≤μ →
      ‖chartGradientMap E y (r y+b • EuclideanSpace.single k 1)‖≤μ →
      ∀ v : EuclideanSpace ℝ (Fin n),
      (∫ t in a..b,‖fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L weight
        (yy,r yy+t • EuclideanSpace.single k 1)) y v‖)≤
        C*((ε+μ^2)^((p-2)/2))*μ*(b-a+1)*‖v‖ := by
  obtain ⟨Cj,hCj,hJoint⟩ := exists_actual_capped_chart_joint_derivative_line_integral_bound
    E hE hEi K hK hKt weight hw hwc p N hp
  obtain ⟨B,hB,hBudget⟩ := exists_actual_compact_C1_jet_bound K univ hK isOpen_univ
    (subset_univ K) r hr.contDiffOn
  refine ⟨Cj*(B+1),by positivity,?_⟩
  intro μ ε L hμ hμN hε hL y hy k a b hab ha hb v
  let J := cappedUnshiftedChartFlux E p ε L weight
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  have hJ := contDiffOn_cappedUnshiftedChartFlux E hE hEi p ε L hε
    (one_pos.trans_le hL) weight hw
  have heq (t : ℝ) : fderiv ℝ (fun yy => J (yy,r yy+t • e)) y v=
      fderiv ℝ J (y,r y+t • e) (v,fderiv ℝ r y v) := by
    have hmap := (hasFDerivAt_id y).prodMk
      ((hr.differentiable_one y).hasFDerivAt.add_const (t • e))
    have hd := ((hJ.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds
      ⟨hKt hy,mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt.comp y hmap
    change HasFDerivAt (fun yy => J (yy,r yy+t • e)) _ y at hd
    rw [hd.fderiv]
    rfl
  have hfun : (fun t : ℝ => ‖fderiv ℝ (fun yy => J (yy,r yy+t • e)) y v‖)=
      (fun t : ℝ => ‖fderiv ℝ J (y,r y+t • e) (v,fderiv ℝ r y v)‖) :=
    funext fun t => congrArg norm (heq t)
  change (∫ t in a..b,‖fderiv ℝ (fun yy => J (yy,r yy+t • e)) y v‖)≤_
  rw [hfun]
  have hi := hJoint μ ε L hμ hμN hε hL y hy (r y) k a b hab ha hb v (fderiv ℝ r y v)
  have hDrv : ‖fderiv ℝ r y v‖≤B*‖v‖ :=
    ((fderiv ℝ r y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hBudget y hy).2 (norm_nonneg v))
  have hs : (b-a)*‖v‖+‖fderiv ℝ r y v‖≤(B+1)*(b-a+1)*‖v‖ := by
    nlinarith only [hDrv,norm_nonneg v,mul_nonneg
      (mul_nonneg hB.le (sub_nonneg.mpr hab)) (norm_nonneg v)]
  exact hi.trans ((mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg hCj.le hσ.le) hμ.le)).trans_eq (by ring))

end WeightedCalderon.CriticalRegularity
