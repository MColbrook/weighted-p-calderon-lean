module
public import NormalNewtonianPointIdentity
public import NormalLogChartMetric
public import MatrixPointMetricDensity
public import PowerBoundColumnMass
import Mathlib.Tactic

/-! The actual compact-pole Newtonian normal model satisfies its full
metric-volume point law. The rough source R/rho is genuinely locally
integrable, derived from the power estimate in every n>=3, without L2.
Codex AI; attributed metric-density and normal tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local notation "E" => X (m+3)

theorem exists_normalNewtonian_metric_point_law
    (g : MetricField (m+3)) (hg : SmoothMetric univ g)
    (Y Ω : Set E) (hY : IsCompact Y) (hΩ : IsOpen Ω)
    (hYΩ : Y⊆Ω) (hcΩ : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (expMap : E×E → E) (t C : ℝ),
      0<R ∧ ContDiff ℝ ∞ expMap ∧
      NormalCoordinates Y Ω g expMap (fun _ => R) ∧
      0<t ∧ t<R ∧ 0≤C ∧
      ∀ q∈Y,
        let gN : MetricField (m+3) := fun z =>
          normalLogMetricFamily g (fun q => smoothMetricFrame (g q)) expMap (q,z)
        let b : Fin (m+3) → Fin (m+3) → E → ℝ := fun i j z =>
          divergenceCoeff gN z i j-(if i=j then 1 else 0)
        SmoothMetric (ball (0 : E) t) gN ∧
        (∀ z∈ball (0 : E) t,z≠0 →
          |newtonianCoefficientResidual b z|≤C/‖z‖^((m+3)-2)) ∧
        LocallyIntegrableOn (newtonianCoefficientResidual b) (ball (0 : E) t) ∧
        LocallyIntegrableOn
          (fun z => newtonianCoefficientResidual b z/chartVolume gN z)
          (ball (0 : E) t) ∧
        ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
          tsupport phi⊆ball (0 : E) t →
          Integrable (fun z => fundamentalSolution (m+3) z*(-laplace gN phi z))
            (chartVolumeMeasure (ball (0 : E) t) gN) ∧
          Integrable (fun z => newtonianCoefficientResidual b z/chartVolume gN z*phi z)
            (chartVolumeMeasure (ball (0 : E) t) gN) ∧
          (∫ z,fundamentalSolution (m+3) z*(-laplace gN phi z)
            ∂chartVolumeMeasure (ball (0 : E) t) gN)=
            phi 0+∫ z,newtonianCoefficientResidual b z/chartVolume gN z*phi z
              ∂chartVolumeMeasure (ball (0 : E) t) gN := by
  obtain ⟨R,expMap,r,C,hR,hExp,hN,hr,hC,hBound,hPoint⟩ :=
    exists_normalNewtonian_constructed_point_identity (by omega) g hg Y Ω hY hΩ hYΩ hcΩ
  let t : ℝ := min (R/2) (r/2)
  have ht : 0<t := lt_min (half_pos hR) (half_pos hr)
  have htR : t<R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have htr : t≤r := (min_le_right _ _).trans (half_le_self hr.le)
  let e : Frame (m+3) := fun q => smoothMetricFrame (g q)
  have hgΩ : SmoothMetric Ω g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ _),fun x _ => hg.2 x (mem_univ _)⟩
  refine ⟨R,expMap,t,C,hR,hExp,hN,ht,htR,hC,?_⟩
  intro q hq
  let U : Set E := ball (0 : E) t
  let gN : MetricField (m+3) := fun z => normalLogMetricFamily g e expMap (q,z)
  let b : Fin (m+3) → Fin (m+3) → E → ℝ := fun i j z =>
    divergenceCoeff gN z i j-(if i=j then 1 else 0)
  have hU : IsOpen U := isOpen_ball
  have hUR : U⊆ball (0 : E) R := ball_subset_ball htR.le
  have hUr : U⊆closedBall (0 : E) r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall htr)
  have hgNR := smoothMetric_normalLogMetricFamily_on_ball hgΩ hExp hN e hq
    (normalLogCanonicalFrame_orthonormal g hg q)
  have hgN : SmoothMetric U gN :=
    ⟨fun i j => (hgNR.1 i j).mono hUR,fun z hz => hgNR.2 z (hUR hz)⟩
  have hb (i j : Fin (m+3)) : ContDiffOn ℝ ∞ (b i j) U :=
    (contDiffOn_divergenceCoeff hgN i j).sub contDiffOn_const
  have hBC (z : E) (hz : z∈U) (hz0 : z≠0) :
      |newtonianCoefficientResidual b z|≤C/dist z 0^((m+3)-2) := by
    simpa only [dist_zero_right,b,gN,e,normalLogCoefficientFamily,divergenceCoeff,chartVolume]
      using hBound q hq z (hUr hz) hz0
  have hCont : ContinuousOn (newtonianCoefficientResidual b) (U\{0}) := by
    intro z hz
    have hz0 : z≠0 := by simpa only [mem_singleton_iff] using hz.2
    have hf : ContDiffAt ℝ ∞ (fundamentalSolution (m+3)) z :=
      contDiffAt_fundamentalSolution (m+3) z hz0
    have hResidual : ContDiffAt ℝ ∞ (newtonianCoefficientResidual b) z := by
      unfold newtonianCoefficientResidual scalarMatrixNegativeDivergence
      apply ContDiffAt.sum
      intro i hi
      apply ContDiffAt.sum
      intro j hj
      exact ((((hb i j).contDiffAt (hU.mem_nhds hz.1)).mul
        (hf.partialDeriv j (by simp))).partialDeriv i (by simp)).neg
    exact hResidual.continuousAt.continuousWithinAt
  have hRf := power_bound_column_integrableOn (by omega) U hU.measurableSet
    0 t ht (Subset.refl _) (newtonianCoefficientResidual b) hCont C hC hBC
  have hPhi : LocallyIntegrableOn (fundamentalSolution (m+3)) U :=
    (locallyIntegrable_fundamentalSolution (m+3)).locallyIntegrableOn _
  have hMatrixPoint (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi)
      (hc : HasCompactSupport phi) (hs : tsupport phi⊆U) :
      (∫ z,fundamentalSolution (m+3) z*scalarMatrixNegativeDivergence
        (fun i j y => divergenceCoeff gN y i j) phi z)=
      phi 0+∫ z,newtonianCoefficientResidual b z*phi z := by
    let phiR : 𝓓(⟨ball (0 : E) r,isOpen_ball⟩,ℝ) :=
      ⟨phi,hphi,hc,hs.trans (ball_subset_ball htr)⟩
    have hp := hPoint q hq phiR
    have hPR : (phiR : E → ℝ)=phi := rfl
    rw [hPR] at hp
    simpa only [b,gN,e,normalLogCoefficientFamily,divergenceCoeff,chartVolume] using hp
  obtain ⟨hSource,hMetricPoint⟩ := matrix_point_law_to_metric_volume
    U hU gN hgN 0 (fundamentalSolution (m+3)) (newtonianCoefficientResidual b)
    hPhi hRf.locallyIntegrableOn hMatrixPoint
  exact ⟨hgN,fun z hz hz0 => by simpa only [dist_zero_right] using hBC z hz hz0,
    hRf.locallyIntegrableOn,hSource,hMetricPoint⟩

end WeightedCalderon.DistributionRegularity
