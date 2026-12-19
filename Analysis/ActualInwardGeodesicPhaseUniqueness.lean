module
public import ClosedInteriorMetricSprayAgreement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic
/-! Genuine inward geodesic uniqueness for two ambient representatives of
the SAME closed-interior metric. Both actual trajectories lie in the true
interior matching room. A compact cutoff of the actual spray supplies the
Lipschitz ODE; no uniqueness, derivative or integral-curve certificate.
The trajectory-room input is discharged by actual chosen normal collars.
Codex AI, attributed Mathlib ODE uniqueness and
the pinned geodesicFlow derivative/radial equations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN
open scoped ContDiff Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_geodesic_phase_eq_on_unit_inward_interval
    {n : ℕ} (Ω V : Set (X n)) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (g G : MetricField n) (hg : SmoothMetric univ g) (hG : SmoothMetric univ G)
    (hEq : EqOn g G (closure Ω∩V))
    (Fg FG : GeodesicPhase n→ℝ→GeodesicPhase n) {rg rG : ℝ}
    (hFg : GeodesicFlowOn (fun _ => g) (({0} : Set ℝ)×ˢfrontier Ω) rg Fg)
    (hFG : GeodesicFlowOn (fun _ => G) (({0} : Set ℝ)×ˢfrontier Ω) rG FG)
    (x : X n) (hx : x∈frontier Ω) (v : X n)
    (hvg : v∈closedBall 0 rg) (hvG : v∈closedBall 0 rG)
    (hRooms : ∀ t∈Icc (0 : ℝ) 1,
      (Fg (0,x,v) t).2.1∈closure Ω∩V ∧
      (FG (0,x,v) t).2.1∈closure Ω∩V) :
    EqOn (Fg (0,x,v)) (FG (0,x,v)) (Icc (0 : ℝ) 1) := by
  let q0 : GeodesicPhase n := (0,x,v)
  have hc1 : Continuous (Fg q0) :=
    hFg.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hc2 : Continuous (FG q0) :=
    hFG.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  let K := (Fg q0 '' Icc (0 : ℝ) 1)∪(FG q0 '' Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.image hc1).union (isCompact_Icc.image hc2)
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.exists_pos_norm_lt
  let χ : ContDiffBump (0 : GeodesicPhase n) := ⟨R,R+1,hR,lt_add_one R⟩
  have hSpray : ContDiff ℝ ∞ (geodesicSpray (fun _ => G)) := by
    apply contDiff_geodesicSpray
    · intro i j
      exact (contDiffOn_univ.mp (hG.1 i j)).comp contDiff_snd
    · intro _ y
      exact hG.2 y (mem_univ y)
  let W : GeodesicPhase n→GeodesicPhase n :=
    fun q => χ q • geodesicSpray (fun _ => G) q
  have hW : ContDiff ℝ ∞ W := χ.contDiff.smul hSpray
  have hWc : HasCompactSupport W := χ.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := hW.lipschitzWith_of_hasCompactSupport hWc (by simp)
  have hW_eq : EqOn W (geodesicSpray (fun _ => G)) K := by
    intro q hq
    have hχ : χ q=1 := χ.one_of_mem_closedBall
      (ball_subset_closedBall (mem_ball_zero_iff.mpr (hKR q hq)))
    simp only [W,hχ,one_smul]
  have hPhase1 (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : Fg q0 t∈K :=
    Or.inl ⟨t,ht,rfl⟩
  have hPhase2 (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : FG q0 t∈K :=
    Or.inr ⟨t,ht,rfl⟩
  apply ODE_solution_unique (v := fun _ => W) (fun _ => hL)
    hc1.continuousOn ?_ hc2.continuousOn ?_
    ((hFg.initial q0).trans (hFG.initial q0).symm)
  · intro t ht
    have htClosed : t∈Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have htTwo : t∈Icc (-2 : ℝ) 2 := by constructor <;> linarith [ht.1,ht.2]
    have hd := hFg.derivative (0,x) ⟨rfl,hx⟩ v hvg t htTwo
    have he := actual_geodesic_sprays_eq_on_closed_interior_of_metric_agreement
      Ω V hΩ hV g G hg hG hEq (Fg q0 t) (hRooms t htClosed).1
    rw [hW_eq (hPhase1 t htClosed),←he]
    exact hd.hasDerivWithinAt
  · intro t ht
    have htClosed : t∈Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have htTwo : t∈Icc (-2 : ℝ) 2 := by constructor <;> linarith [ht.1,ht.2]
    rw [hW_eq (hPhase2 t htClosed)]
    exact (hFG.derivative (0,x) ⟨rfl,hx⟩ v hvG t htTwo).hasDerivWithinAt

end WeightedCalderon.GreenSource
