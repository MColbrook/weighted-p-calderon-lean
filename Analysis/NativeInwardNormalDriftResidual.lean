module
public import NativeNormalDriftParametricResidual

/-! Genuine inward-bump mixed residuals for arbitrary actual smooth normal drift. Restriction retains the entire inward tube and SAME triangular Taylor transport data; the outward bump derivatives are proved zero on their actual plateau. Codex AI; attributed pinned generic residual and previous metric proof pattern reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem actualNormalDriftParametricLayerCoefficients_finiteWave_domain_independent
    {O₁ O₂ : Set (X (n+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g : MetricField (n+1)) (hg₁ : SmoothMetric O₁ g) (hg₂ : SmoothMetric O₂ g)
    (bvec : X (n+1) → Fin (n+1) → ℝ)
    (hDrift1 : ∀ i,ContDiffOn ℝ ∞ (fun x => bvec x i) O₁)
    (hDrift2 : ∀ i,ContDiffOn ℝ ∞ (fun x => bvec x i) O₂)
    (a : X n × X n → ℂ) (η : ℝ → ℝ) (phase : X n × X n → ℝ)
    (M : ℕ) (h : ℝ) :
    (actualNormalDriftParametricLayerCoefficients hO₁ g hg₁ bvec hDrift1).finiteWave a η phase M h=
      (actualNormalDriftParametricLayerCoefficients hO₂ g hg₂ bvec hDrift2).finiteWave a η phase M h := rfl

theorem actualNormalDriftParametricLayerCoefficients_traceCoefficient_domain_independent
    {O₁ O₂ : Set (X (n+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g : MetricField (n+1)) (hg₁ : SmoothMetric O₁ g) (hg₂ : SmoothMetric O₂ g)
    (bvec : X (n+1) → Fin (n+1) → ℝ)
    (hDrift1 : ∀ i,ContDiffOn ℝ ∞ (fun x => bvec x i) O₁)
    (hDrift2 : ∀ i,ContDiffOn ℝ ∞ (fun x => bvec x i) O₂)
    (a : X n × X n → ℂ) (j : ℕ) :
    (actualNormalDriftParametricLayerCoefficients hO₁ g hg₁ bvec hDrift1).traceCoefficient a j=
      (actualNormalDriftParametricLayerCoefficients hO₂ g hg₂ bvec hDrift2).traceCoefficient a j := rfl

theorem actualNormalDriftParametricLayerCoefficients_inward_bump_residual_order
    {O : Set (X (n+1))} (hO : IsOpen O)
    (g : MetricField (n+1)) (hg : SmoothMetric O g)
    (bvec : X (n+1) → Fin (n+1) → ℝ)
    (hDrift : ∀ i,ContDiffOn ℝ ∞ (fun x => bvec x i) O)
    {K K₀ : Set (X n × X n)} (hK : IsCompact K)
    (hKU : K⊆actualMetricLayerBase O)
    (hK₀ : IsClosed K₀) (hK₀U : K₀⊆actualMetricLayerBase O)
    (a : X n × X n → ℂ) (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase O))
    (ha0 : ∀ q∉K₀,a q=0)
    {J : Set ((X n × X n) × ℝ)} (hJ : IsCompact J)
    (hJK : ∀ q∈J,q.1∈K) (hJ0 : ∀ q∈J,0 ≤ q.2)
    (hJseg : ∀ q∈J,∀ s∈Icc (0 : ℝ) 1,signedLayerCoordinates (q.1.2,s*q.2)∈O)
    (η : ContDiffBump (0 : ℝ)) (R N : ℕ) :
    let B := actualNormalDriftParametricLayerCoefficients hO g hg bvec hDrift
    let w (h : ℝ) := B.finiteWave a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) (R+2*N+1) h
    let A' := fun q : (X n × X n) × ℝ => Matrix.of
      (fun i j : Fin n => (((g (signedLayerCoordinates (q.1.2,q.2)))⁻¹ i.succ j.succ : ℝ) : ℂ))
    let τ' := fun q : (X n × X n) × ℝ =>
      ((-2*bvec (signedLayerCoordinates (q.1.2,q.2)) 0 : ℝ) : ℂ)
    let b' := fun q : (X n × X n) × ℝ => fun i : Fin n =>
      (bvec (signedLayerCoordinates (q.1.2,q.2)) i.succ : ℂ)
    SmoothCollarContribution J (fun h => jointSplitOperator A' τ' b' (w h))
      N (fun h => h^R) := by
  let O' := O ∩ {z : X (n+1) | -(η.rIn/2)<z 0}
  have hO' : IsOpen O' :=
    hO.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n+1))).continuous)
  have hO'O : O'⊆O := inter_subset_left
  have hg' : SmoothMetric O' g :=
    ⟨fun i j => (hg.1 i j).mono hO'O,fun x hx => hg.2 x hx.1⟩
  have hDrift' (i : Fin (n+1)) : ContDiffOn ℝ ∞ (fun x => bvec x i) O' :=
    (hDrift i).mono hO'O
  have hBase : actualMetricLayerBase O⊆actualMetricLayerBase O' := by
    intro q hq
    refine ⟨hq.1,hq.2,?_⟩
    change -(η.rIn/2)<signedLayerCoordinates (q.2,(0 : ℝ)) 0
    rw [signedLayerCoordinates_height]
    linarith [η.rIn_pos]
  have hSeg : ∀ q∈J,∀ s∈Icc (0 : ℝ) 1,
      signedLayerCoordinates (q.1.2,s*q.2)∈O' := by
    intro q hq s hs
    refine ⟨hJseg q hq s hs,?_⟩
    change -(η.rIn/2)<signedLayerCoordinates (q.1.2,s*q.2) 0
    rw [signedLayerCoordinates_height]
    have hprod := mul_nonneg hs.1 (hJ0 q hq)
    linarith [η.rIn_pos]
  have hZero : ∀ q∈actualMetricLayerDomain O',q.2<η.rIn/2 →
      deriv η q.2=0 ∧ deriv (deriv η) q.2=0 := by
    intro q hq ht
    have hl : -(η.rIn/2)<q.2 := by
      have hh := hq.2
      change -(η.rIn/2)<signedLayerCoordinates (q.1.2,q.2) 0 at hh
      simpa only [signedLayerCoordinates_height] using hh
    have hAbs : |q.2|<η.rIn := abs_lt.mpr ⟨by linarith [η.rIn_pos],
      by linarith [η.rIn_pos]⟩
    have hBall : q.2∈Metric.ball (0 : ℝ) η.rIn := by
      simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hAbs
    have he : (η : ℝ → ℝ)=ᶠ[nhds q.2] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hBall)
        (fun x hx => η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx))
    constructor
    · rw [he.deriv_eq]
      simp
    · rw [he.deriv.deriv_eq]
      simp
  have H := actualNormalDriftParametricLayerCoefficients_arbitrary_residual_order hO' g hg' bvec hDrift'
    hK (hKU.trans hBase) hK₀ (hK₀U.trans hBase) a
    (ha.mono (fun _ hq => ⟨hq.1,hq.2.1⟩)) ha0 hJ hJK hSeg η η.contDiff
    (half_pos η.rIn_pos) hZero R N
  exact H

end WeightedCalderon.DistributionRegularity
