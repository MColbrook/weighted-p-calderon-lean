module
public import ParametricPhysicalMetricTrial

/-! Exact normal derivative of the genuine physical parametric trial.
The actual local chart gives the needed equality germ at the entire face.
The normal cutoff derivative is derived from its unit germ. This proves the
finite normal-trace polynomial itself, not a wave-energy surrogate.
Codex AI; attributed pinned profile trace/transport
and Mathlib actual derivative germs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem physicalParametricLayerTrial_dephased_normal_trace
    {U : Set (P × X n)} (B : ParametricLayerCoefficients (n := n) U)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (a : P × X n → ℂ) (η : ContDiffBump (0 : ℝ))
    (phase : P × X n → ℝ) (M : ℕ) (h : ℝ) (p : P)
    {y : X n} (hy : signedLayerCoordinates (y,0)∈Ψ.source) :
    (Complex.exp (Complex.I * (phase (p,y)/h : ℝ)))⁻¹ *
      deriv (fun t : ℝ => physicalParametricLayerTrial B Ψ a η phase M h
        (p,Ψ (signedLayerCoordinates (y,t)))) 0=
      ∑ j∈Finset.range (M+1),((h : ℂ)^j/(h : ℂ))*B.traceCoefficient a j (p,y) := by
  have he : (fun t : ℝ => physicalParametricLayerTrial B Ψ a η phase M h
      (p,Ψ (signedLayerCoordinates (y,t))))=ᶠ[nhds (0 : ℝ)]
      (fun t => B.finiteWave a η phase M h ((p,y),t)) := by
    have hMap : Continuous (fun t : ℝ => signedLayerCoordinates (y,t)) :=
      signedLayerCoordinates.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hMap.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds hy)] with t ht
    rw [physicalParametricLayerTrial_on_chart B Ψ a η phase M h p ht,
      signedLayerCoordinates.symm_apply_apply]
  have hηEq : (η : ℝ → ℝ)=ᶠ[nhds (0 : ℝ)] fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self η.rIn_pos))
      (fun _ ht => η.one_of_mem_closedBall (Metric.ball_subset_closedBall ht))
  have hη : HasDerivAt (η : ℝ → ℝ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hηEq
  rw [he.deriv_eq]
  exact B.finiteWave_dephased_normal a η hη
    (η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)) phase M h (p,y)

theorem physicalParametricLayerTrial_normal_trace_coefficients
    {U : Set (P × X n)} (hU : IsOpen U)
    (B : ParametricLayerCoefficients (n := n) U)
    {K : Set (P × X n)} (hK : IsClosed K)
    (a : P × X n → ℂ) (ha : ContDiffOn ℝ ∞ a U)
    (ha0 : ∀ q∉K,a q=0) :
    (∀ j,ContDiffOn ℝ ∞ (fun q => -B.traceCoefficient a j q) U) ∧
    (∀ q,-B.traceCoefficient a 0 q=(B.kappa q : ℂ)*a q) ∧
    ∀ j,∀ q∉K,-B.traceCoefficient a j q=0 := by
  refine ⟨fun j => (B.traceCoefficient_contDiffOn hU hK a ha ha0 j).neg,?_,?_⟩
  · intro q
    rw [B.traceCoefficient_zero]
    ring
  · intro j q hq
    rw [B.traceCoefficient_eq_zero_of_notMem hU hK a ha ha0 j hq,neg_zero]

end WeightedCalderon.GreenSource
