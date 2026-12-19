module
public import NativeMetricGreenPowerColumnLaw
public import NativeWeightedColumnMatrixLaw
public import SmoothMetricExtension
public import ScalarMatrixGermLocality
import Mathlib.Tactic

/-! Original native metric Green data give a common physical matrix-column room.
A genuine global smooth SPD metric germ is constructed. Its literal matrix
column laws and power bound refer to the ORIGINAL SAME scalar G. Coefficient
germs and compact support justify all global test equalities; no Green or
leading-coefficient certificate is introduced. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local notation "E" => X (m+3)

theorem exists_native_metric_green_matrix_column_room
    (S : Opens E) (g : MetricField (m+3)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (by omega) S S g hg psi)=
        ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi=T (nativeProductTestSwap S S psi))
    (G : E×E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E×E => chartVolume g p.1*G p*chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E×E))) ⊤)
    (h0 : (0 : E)∈(S : Set E)) :
    ∃ (g0 : MetricField (m+3)) (U : Set E) (R Cg : ℝ),
      SmoothMetric univ g0 ∧ IsOpen U ∧ (0 : E)∈U ∧ U⊆(S : Set E) ∧
      EqOn g0 g U ∧ 0<R ∧ 0≤Cg ∧ closedBall (0 : E) R⊆U ∧
      (∀ x∈closedBall (0 : E) R,∀ q∈closedBall (0 : E) R,x≠q →
        |G (x,q)|≤Cg/dist x q^(m+1)) ∧
      ∀ q∈closedBall (0 : E) R,
        ∀ phi : E → ℝ,ContDiff ℝ ∞ phi → HasCompactSupport phi →
          tsupport phi⊆ball (0 : E) R →
          Integrable (fun x => G (x,q)*scalarMatrixNegativeDivergence
            (fun i j y => divergenceCoeff g0 y i j) phi x) ∧
          (∫ x,G (x,q)*scalarMatrixNegativeDivergence
            (fun i j y => divergenceCoeff g0 y i j) phi x)=phi q := by
  obtain ⟨U,g0,hU,h0U,hUS,hg0,hEq⟩ :=
    exists_global_smoothMetric_of_local (S : Set E) S.isOpen g hg 0 h0
  obtain ⟨rc,rcMass,Mc,hrc,hrcMass,hrc1,hMc,hcS,Ωc,hΩc,hgΩc,hColumns⟩ :=
    exists_native_metric_green_power_column_laws (m := m+2) (by omega)
      S g hg T hT hSym G hG hToff h0
  obtain ⟨rp,hrp,hpS,hAll⟩ :=
    nativeMetricGreen_exists_sharp_derivative_bounds_all_orders (m := m+2)
      (by omega) S g hg T hT hSym G hG hToff h0
  obtain ⟨Cg,hCg,hPower⟩ := hAll 0
  obtain ⟨e,he,heU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let R : ℝ := min (rc/8) (min rp (e/2))
  have hR : 0<R := lt_min (by positivity) (lt_min hrp (half_pos he))
  have hRrc : R≤rc/8 := min_le_left _ _
  have hRrp : R≤rp := (min_le_right _ _).trans (min_le_left _ _)
  have hRe : R≤e/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hBU : closedBall (0 : E) R⊆U := by
    intro x hx
    apply heU
    rw [mem_ball_zero_iff]
    have hh := mem_closedBall_zero_iff.mp hx
    exact (hh.trans hRe).trans_lt (half_lt_self he)
  have hBΩc : closedBall (0 : E) R⊆(Ωc : Set E) := by
    intro x hx
    rw [hΩc,mem_ball_zero_iff]
    have hh := (mem_closedBall_zero_iff.mp hx).trans hRrc
    linarith
  have hBQ : closedBall (0 : E) R⊆closedBall (0 : E) (rc/4) := by
    apply closedBall_subset_closedBall
    linarith
  have hCoefficients (x : E) (hx : x∈U) (i j : Fin (m+3)) :
      (fun y => divergenceCoeff g0 y i j)=ᶠ[nhds x]
        (fun y => divergenceCoeff g y i j) := by
    filter_upwards [hU.eventually_mem hx] with y hy
    change Real.sqrt (g0 y).det*(g0 y)⁻¹ i j=
      Real.sqrt (g y).det*(g y)⁻¹ i j
    rw [hEq hy]
  refine ⟨g0,U,R,Cg,hg0,hU,h0U,hUS,hEq,hR,hCg,hBU,?_,?_⟩
  · intro x hx q hq hxq
    have hx' := (closedBall_subset_closedBall hRrp) hx
    have hq' := (closedBall_subset_closedBall hRrp) hq
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.add_zero,
      show m+2+1-2=m+1 by omega] using
      hPower x hx' q hq' hxq 0 (Nat.le_refl 0)
  · intro q hq phi hphi hc hSupp
    obtain ⟨hWeighted,hMass,hLaw⟩ := hColumns q (hBQ hq)
    obtain ⟨hGq,hMatrix⟩ := native_weighted_metric_column_implies_matrix_point_law
      Ωc g hgΩc q (fun x => G (x,q)) hWeighted hLaw
    have hSuppΩc : tsupport phi⊆(Ωc : Set E) :=
      hSupp.trans (ball_subset_closedBall.trans hBΩc)
    obtain ⟨hInt,hValue⟩ := hMatrix phi hphi hc hSuppΩc
    have hScalar (x : E) :
        scalarMatrixNegativeDivergence (fun i j y => divergenceCoeff g0 y i j) phi x=
        scalarMatrixNegativeDivergence (fun i j y => divergenceCoeff g y i j) phi x := by
      by_cases hx : x∈tsupport phi
      · exact scalarMatrixNegativeDivergence_coeff_germ _ _ phi x
          (hCoefficients x (hBU (ball_subset_closedBall (hSupp hx))))
      · rw [scalarMatrixNegativeDivergence_zero_off_tsupport _ phi x hx,
          scalarMatrixNegativeDivergence_zero_off_tsupport _ phi x hx]
    exact ⟨by simpa only [hScalar] using hInt,by simpa only [hScalar] using hValue⟩

end WeightedCalderon.DistributionRegularity
