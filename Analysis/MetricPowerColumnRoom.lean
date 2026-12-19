module
public import PowerBoundColumnMass
public import NativeMetricGreenSharpDerivativeBounds
import Mathlib.Tactic

/-! A literal power bound on one room supplies genuine density-weighted column
L1 and uniform O(r^2) ball mass on a smaller fixed room. The density bound,
window geometry and constants before ALL poles are constructed.
The native caller derives the sole displayed power bound from original data.
New AI proof Codex AI; attributed metric/Mathlib tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_metric_power_column_room
    (hn : 3 ≤ m+1) (S : Opens E) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set E) g)
    (G : E×E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (rho : ℝ) (hrho : 0<rho) (hRoom : closedBall (0 : E) rho⊆(S : Set E))
    (C : ℝ) (hC : 0≤C)
    (hPower : ∀ x∈closedBall (0 : E) rho,∀ q∈closedBall (0 : E) rho,x≠q →
      |G (x,q)|≤C/dist x q^((m+1)-2)) :
    ∃ R M : ℝ,0<R ∧ R≤1 ∧ 0≤M ∧
      ∀ q∈closedBall (0 : E) (rho/4),
        q∈ball (0 : E) (rho/2) ∧
        closedBall q R⊆ball (0 : E) (rho/2) ∧
        LocallyIntegrableOn (fun x => G (x,q)*chartVolume g x) (ball (0 : E) (rho/2)) ∧
        ∀ r : ℝ,0<r → r≤R →
          (∫ x in closedBall q r,|G (x,q)*chartVolume g x|)≤M*r^2 := by
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0 : E) rho).exists_bound_of_continuousOn
    ((contDiffOn_metric_volume hg).continuousOn.mono hRoom)
  let B : ℝ := max N 0
  have hB : 0≤B := le_max_right _ _
  have hVol (x : E) (hx : x∈closedBall (0 : E) rho) : |chartVolume g x|≤B := by
    have hnx : |chartVolume g x|≤N := by
      simpa only [chartVolume,Real.norm_eq_abs] using hN x hx
    exact hnx.trans (le_max_left _ _)
  let A : ℝ := C*B
  have hA : 0≤A := mul_nonneg hC hB
  have hBound (x q : E) (hx : x∈closedBall (0 : E) rho)
      (hq : q∈closedBall (0 : E) rho) (hxq : x≠q) :
      |G (x,q)*chartVolume g x|≤A/dist x q^((m+1)-2) := by
    rw [abs_mul]
    calc
      |G (x,q)| * |chartVolume g x| ≤
          (C/dist x q^((m+1)-2))*B :=
        (mul_le_mul_of_nonneg_right (hPower x hx q hq hxq) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hVol x hx)
            (div_nonneg hC (pow_nonneg dist_nonneg _)))
      _ = A/dist x q^((m+1)-2) := by dsimp [A]; ring
  obtain ⟨M,hM,hClosed⟩ := exists_uniform_power_dominated_closedBall_mass hn
  let R : ℝ := min (rho/8) 1
  have hR : 0<R := by dsimp [R]; positivity
  have hR8 : R≤rho/8 := min_le_left _ _
  have hR1 : R≤1 := min_le_right _ _
  refine ⟨R,A*M,hR,hR1,mul_nonneg hA hM,fun q hq => ?_⟩
  have hqnorm : ‖q‖≤rho/4 := by simpa only [mem_closedBall,dist_zero_right] using hq
  have hqOuter : q∈closedBall (0 : E) rho := by
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hqS : q∈(S : Set E) := hRoom hqOuter
  have hqΩ : q∈ball (0 : E) (rho/2) := by
    rw [mem_ball,dist_zero_right]
    linarith
  have hBall : closedBall q R⊆ball (0 : E) (rho/2) := by
    intro x hx
    have hxq : dist x q≤R := hx
    rw [mem_ball]
    calc
      dist x 0 ≤ dist x q+dist q 0 := dist_triangle _ _ _
      _ < rho/2 := by rw [dist_zero_right]; linarith
  let Ω : Opens E := ⟨ball (0 : E) (rho/2),isOpen_ball⟩
  have hΩOuter : (Ω : Set E)⊆closedBall (0 : E) rho := by
    intro x hx
    have hxn : ‖x‖<rho/2 := by
      change x∈ball (0 : E) (rho/2) at hx
      simpa only [mem_ball,dist_zero_right] using hx
    rw [mem_closedBall,dist_zero_right]
    linarith
  have hΩS : Ω≤S := hΩOuter.trans hRoom
  have hΩq : (Ω : Set E)⊆ball q (2*rho) := by
    intro x hx
    have hxn : ‖x‖<rho/2 := by
      change x∈ball (0 : E) (rho/2) at hx
      simpa only [mem_ball,dist_zero_right] using hx
    rw [mem_ball]
    calc
      dist x q ≤ dist x 0+dist 0 q := dist_triangle _ _ _
      _ < 2*rho := by rw [dist_zero_right,dist_zero_left]; linarith
  have hContΩ : ContinuousOn (fun x => G (x,q)*chartVolume g x)
      ((Ω : Set E) \ {q}) :=
    ((hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hΩS hx.1,hqS,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)).mul
      ((contDiffOn_metric_volume hg).mono (fun x hx => hΩS hx.1))).continuousOn
  have hInt : IntegrableOn (fun x => G (x,q)*chartVolume g x) (Ω : Set E) :=
    power_bound_column_integrableOn hn (Ω : Set E) Ω.isOpen.measurableSet q
      (2*rho) (by positivity) hΩq _ hContΩ A hA
      (fun x hx hxq => hBound x q (hΩOuter hx) hqOuter hxq)
  have hSmallOuter : ball q (rho/2)⊆closedBall (0 : E) rho := by
    intro x hx
    have hxq : dist x q<rho/2 := hx
    rw [mem_closedBall]
    calc
      dist x 0 ≤ dist x q+dist q 0 := dist_triangle _ _ _
      _ ≤ rho := by rw [dist_zero_right]; linarith
  have hContSmall : ContinuousOn (fun x => G (x,q)*chartVolume g x)
      (ball q (rho/2) \ {q}) :=
    ((hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hRoom (hSmallOuter hx.1),hqS,
        fun he => hx.2 (mem_singleton_iff.mpr he)⟩)).mul
      ((contDiffOn_metric_volume hg).mono
        (fun x hx => hRoom (hSmallOuter hx.1)))).continuousOn
  refine ⟨hqΩ,hBall,hInt.locallyIntegrableOn,?_⟩
  intro r hr hrR
  have hrad : 2*r≤rho/2 := by linarith
  exact (hClosed q (rho/2) _ A hA hContSmall
    (fun x hx hxq => hBound x q (hSmallOuter hx) hqOuter hxq) r hr hrad).2

end WeightedCalderon.DistributionRegularity
