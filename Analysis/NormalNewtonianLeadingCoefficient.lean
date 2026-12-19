module
public import NormalNewtonianMetricNormError
public import NormalizedInversePowerDifference
/-! Exact uniform leading metric-quadratic coefficient of the ACTUAL normal
Newtonian parametrix. No Taylor, inverse-norm or leading coefficient estimate
is a caller premise. The true Phi normalization and actual inverse geometry
supply all constants before both points. Codex AI; attributed PDEAtlas
Newtonian normalization and canonical normal/frame proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN PotentialTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local instance : Nontrivial (Fin (m+3)) := Fin.nontrivial_iff_two_le.mpr (by omega)
local instance : Fact (0<m+3) := ⟨by omega⟩
local notation "E" => X (m+3)

theorem normalNewtonian_uniform_metric_quadratic_leading_bound
    (g : MetricField (m+3)) (hg : SmoothMetric univ g)
    (K Ω : Set E) (expMap : E×E → E) (hExp : ContDiff ℝ ∞ expMap)
    (R : ℝ) (hN : NormalCoordinates K Ω g expMap (fun _ => R))
    (q0 : E) (s t : ℝ) (ht : 0≤t)
    (D : Set (E×E)) (Z : E×E → E) (hD : IsOpen D) (hZ : ContDiffOn ℝ ∞ Z D)
    (hRoom : closedBall q0 s ×ˢ closedBall q0 s ⊆ D)
    (hCenters : closedBall q0 s ⊆ K)
    (hNorm : ∀ p∈closedBall q0 s ×ˢ closedBall q0 s,‖Z p‖≤t)
    (hForward : ∀ p∈closedBall q0 s ×ˢ closedBall q0 s,
      normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p)=p.1)
    (hDiag : ∀ q∈closedBall q0 s,Z (q,q)=0) :
    ∃ C≥0,∀ x∈closedBall q0 s,∀ q∈closedBall q0 s,x≠q →
      (dist x q)^(m+1)*
        |fundamentalSolution (m+3) (Z (x,q))-
          (1/(((m+1 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+3)))/
            (Real.sqrt (metricPair g q (x-q) (x-q)))^(m+1)|≤C*dist x q := by
  obtain ⟨c,B,hc,hB,hError⟩ := normalNewtonian_inverse_metric_norm_error
    g hg K Ω expMap hExp R hN q0 s t ht D Z hD hZ hRoom hCenters hNorm hForward hDiag
  let A : ℝ := 1/(((m+1 : ℕ) : ℝ)*PDE.Analysis.unitSphereArea (m+3))
  have hA : 0≤A := by
    dsimp only [A]
    exact (one_div_pos.mpr (mul_pos (by positivity) PDE.Analysis.unitSphereArea_pos)).le
  have hPhi (z : E) : fundamentalSolution (m+3) z=A*(‖z‖^(m+1))⁻¹ := by
    rw [fundamentalSolution_of_three_le (by omega)]
    have hn : ((m+3 : ℕ) : ℝ)-2=((m+1 : ℕ) : ℝ) := by push_cast;ring
    rw [hn,show (m+3)-2=m+1 by omega]
    dsimp only [A]
    rw [PDE.Analysis.unitSphereArea_eq]
    simp only [one_div,mul_inv]
    ring
  let C : ℝ := A*((m+1 : ℕ) : ℝ)*(max 1 c⁻¹)^(m+1)*(B/c^2)
  have hC : 0≤C := by dsimp only [C];positivity
  refine ⟨C,hC,fun x hx q hq hxq => ?_⟩
  obtain ⟨hU,hV,hGap⟩ := hError x hx q hq
  have hP := normalized_inverse_power_difference_bound
    (m+1) (dist x q) ‖Z (x,q)‖ (Real.sqrt (metricPair g q (x-q) (x-q)))
    c B (dist_pos.mpr hxq) hc hB hU hV hGap
  change (dist x q)^(m+1)*
    |fundamentalSolution (m+3) (Z (x,q))-A/
      (Real.sqrt (metricPair g q (x-q) (x-q)))^(m+1)|≤C*dist x q
  calc
    _ = A*((dist x q)^(m+1)*
        |(‖Z (x,q)‖^(m+1))⁻¹-
          ((Real.sqrt (metricPair g q (x-q) (x-q)))^(m+1))⁻¹|) := by
      rw [hPhi,div_eq_mul_inv,← mul_sub,abs_mul,abs_of_nonneg hA]
      ring
    _ ≤ A*(((m+1 : ℕ) : ℝ)*(max 1 c⁻¹)^(m+1)*(B/c^2)*dist x q) :=
      mul_le_mul_of_nonneg_left hP hA
    _ = C*dist x q := by dsimp only [C];ring

end WeightedCalderon.DistributionRegularity
end
