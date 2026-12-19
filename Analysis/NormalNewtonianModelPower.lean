module
public import NormalNewtonianPowerParametrix
public import NormalLogDistanceComparison
import Mathlib.Tactic

/-! Uniform physical inverse-power domination and genuine off-diagonal
smoothness of the actual normal Newtonian model. Compact derivative
comparability and the proved Phi_n jet estimate supply the bound; no
model-cap or leading-asymptotic certificate is supplied.
New assembly Codex AI; accepted normal geometry is reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric CalderonN PotentialTheory
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local instance : Nontrivial (Fin (m+3)) := Fin.nontrivial_iff_two_le.mpr (by omega)
local notation "E" => X (m+3)

theorem normalNewtonian_joint_model_power_and_smoothness
    (g : MetricField (m+3)) (hg : SmoothMetric univ g)
    (K Ω : Set E) (expMap : E × E → E) (hExp : ContDiff ℝ ∞ expMap)
    (R : ℝ) (hNormal : NormalCoordinates K Ω g expMap (fun _ => R))
    (q0 : E) (s t : ℝ) (ht : 0≤t)
    (D : Set (E × E)) (Z : E × E → E) (hD : IsOpen D)
    (hZ : ContDiffOn ℝ ∞ Z D)
    (hRoom : closedBall q0 s ×ˢ closedBall q0 s ⊆ D)
    (hCenters : closedBall q0 s⊆K)
    (hNorm : ∀ p∈closedBall q0 s ×ˢ closedBall q0 s,‖Z p‖≤t)
    (hForward : ∀ p∈closedBall q0 s ×ˢ closedBall q0 s,
      normalLogChartMap (fun q => smoothMetricFrame (g q)) expMap p.2 (Z p)=p.1)
    (hDiag : ∀ q∈closedBall q0 s,Z (q,q)=0) :
    (∃ C≥0,∀ p∈closedBall q0 s ×ˢ closedBall q0 s,p.1≠p.2 →
      |fundamentalSolution (m+3) (Z p)|≤C/dist p.1 p.2^((m+3)-2)) ∧
    ContDiffOn ℝ ∞ (fun p => fundamentalSolution (m+3) (Z p))
      (OffDiagonal (ball q0 s)) := by
  let e : Frame (m+3) := fun q => smoothMetricFrame (g q)
  have he := normalLogCanonicalFrame_smooth g hg
  have hNC : NormalCoordinates (closedBall q0 s) Ω g expMap (fun _ => R) :=
    normalCoordinates_mono_centers hNormal hCenters
  obtain ⟨A,hA,B,hB,hDist⟩ := normalLog_inverse_distance_comparison
    e he expMap hExp hNC q0 s t ht D hD Z hZ hRoom (Subset.refl _) hNorm hForward hDiag
  have hZero (p : E×E) (hp : p∈closedBall q0 s ×ˢ closedBall q0 s)
      (hne : p.1≠p.2) : Z p≠0 := by
    intro hz
    have hh := hForward p hp
    rw [hz,normalLogChartMap_zero_of_normalCoordinates hNormal e (hCenters hp.2)] at hh
    exact hne hh.symm
  obtain ⟨C,hC,hPhi⟩ := exists_newtonian_kernel_jet_bound (n := m+3) (by omega) 0
  refine ⟨⟨C*B^((m+3)-2),by positivity,?_⟩,?_⟩
  · intro p hp hne
    have hz := hZero p hp hne
    have hnz : 0<‖Z p‖ := norm_pos_iff.mpr hz
    have hdz : 0<dist p.1 p.2 := dist_pos.mpr hne
    have hPhi0 : |fundamentalSolution (m+3) (Z p)|≤C/‖Z p‖^((m+3)-2) := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.add_zero] using hPhi (Z p) hz
    have hPow : dist p.1 p.2^((m+3)-2)≤(B*‖Z p‖)^((m+3)-2) :=
      pow_le_pow_left₀ dist_nonneg (hDist p.1 hp.1 p.2 hp.2).2 _
    refine hPhi0.trans ?_
    apply (div_le_div_iff₀ (pow_pos hnz _) (pow_pos hdz _)).mpr
    exact (mul_le_mul_of_nonneg_left hPow hC).trans_eq (by rw [mul_pow]; ring)
  · intro p hp
    have hpB : p∈closedBall q0 s ×ˢ closedBall q0 s :=
      ⟨ball_subset_closedBall hp.1,ball_subset_closedBall hp.2.1⟩
    exact ((contDiffAt_fundamentalSolution (m+3) (Z p) (hZero p hpB hp.2.2)).comp p
      (hZ.contDiffAt (hD.mem_nhds (hRoom hpB)))).contDiffWithinAt

end WeightedCalderon.DistributionRegularity
