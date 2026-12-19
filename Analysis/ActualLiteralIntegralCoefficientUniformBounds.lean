module
public import ActualLiteralIntegralCoefficientFamilies
public import ActualJointPeriodicJetBounds
/-! Literal D136 common mixed coefficient budgets. This is the ACTUAL integral
coefficient function, not a certificate or alternative factorization.
The full joint derivative in (Y,z), y=hY, bounds all mixed spatial/state
directions with z unscaled. ONE positive h/state radius precedes every
finite derivative order. Codex AI; actual annular germs and compact
periodic jet bounds are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => Space (n+2)

def actualLiteralIntegralCoefficient
    (p : ℝ) (hp : 1<p) (ell theta : E×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta) (v : ℕ→E×ℝ→ℝ) (M : ℕ)
    (c : E→ℝ) (h : ℝ) (hh : 0<h) (hs : |h|<C.radius)
    (i j : Fin (n+2)) (q : E×E) : E :=
  let X := correctedFlattenInverse n p hp ell theta C h hh.ne' hs (h • q.1)
  let L := fderiv ℝ (correctedFlatten n p hp h ell theta) X
  let Z := relativeGradient 0 h
    (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hs) (h • q.1)
  WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
    (transformedFlux p (Real.exp (c X)) L.det L) Z q.2 i j

theorem exists_actual_literal_integral_coefficient_uniform_joint_bounds
    (p : ℝ) (hp : 1<p) (ell theta : E×ℝ→ℝ)
    (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ→E×ℝ→ℝ) (hv : ∀ j,ContDiff ℝ ∞ (v j))
    (hvp : ∀ j,IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : E→ℝ) (hc : ContDiff ℝ ∞ c) (K : Set E) (hK : IsCompact K) :
    ∃ epsilon delta : ℝ,
      0<epsilon ∧ epsilon<C.radius ∧ epsilon≤1 ∧ 0<delta ∧ delta≤1 ∧
      ∀ r : ℕ,∃ B : ℝ,0≤B ∧
        ∀ h : ℝ,∀ hh : 0<h,h≤epsilon → ∀ hs : |h|<C.radius,
          ∀ k : ℕ,k≤r → ∀ i j : Fin (n+2),
            ∀ Y : E,h • Y∈interior K → ∀ z : E,‖z‖≤delta →
              ‖iteratedFDeriv ℝ k
                (actualLiteralIntegralCoefficient p hp ell theta C v M c h hh hs i j)
                (Y,z)‖≤B := by
  classical
  obtain ⟨F,epsilon,delta,he,heR,he1,hd,hd1,hF,hPeriodic,hValue⟩ :=
    exists_actual_literal_integral_coefficient_families
      p hp ell theta C v hv hvp M c hc K hK
  refine ⟨epsilon,delta,he,heR,he1,hd,hd1,?_⟩
  intro r
  have hOne (ij : Fin (n+2)×Fin (n+2)) :=
    exists_actual_joint_scaled_periodic_jet_bound
      (1 : Fin (n+2)) (F ij.1 ij.2) (hF ij.1 ij.2)
      (flattenFastPeriod p) (flattenFastPeriod_pos p hp)
      (hPeriodic ij.1 ij.2) K hK delta r
  choose B hB hBound using hOne
  refine ⟨∑ ij,B ij,Finset.sum_nonneg (fun ij _ => hB ij),?_⟩
  intro h hh hhe hs k hk i j Y hY z hz
  have hh1 : |h|≤1 := by
    rw [abs_of_pos hh]
    exact hhe.trans he1
  have hModel := hBound (i,j) h hh1 k hk Y (interior_subset hY) z hz
  have hPhase (Y' : E) : (h • Y') 1/h=Y' 1 := by
    change h*Y' 1/h=Y' 1
    apply (div_eq_iff hh.ne').mpr
    ring
  have hSlowContinuous : Continuous (fun q : E×E => h • q.1) :=
    (h • ContinuousLinearMap.fst ℝ E E).continuous
  have hSlow : ∀ᶠ q : E×E in 𝓝 (Y,z),h • q.1∈interior K :=
    (isOpen_interior.preimage hSlowContinuous).mem_nhds hY
  have hState : ∀ᶠ q : E×E in 𝓝 (Y,z),‖q.2‖<2*delta :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (lt_of_le_of_lt hz (by linarith : delta<2*delta))
  have hGerm :
      (fun q : E×E => F i j (((h • q.1,q.1 1),h),q.2)) =ᶠ[𝓝 (Y,z)]
        actualLiteralIntegralCoefficient p hp ell theta C v M c h hh hs i j := by
    filter_upwards [hSlow,hState] with q hqSlow hqState
    have hEq := hValue h hh hhe hs (h • q.1) (interior_subset hqSlow)
      q.2 hqState.le i j
    simpa only [hPhase,actualLiteralIntegralCoefficient] using hEq
  have hJet := (hGerm.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds
  rw [←hJet]
  exact hModel.trans
    (Finset.single_le_sum (fun ij _ => hB ij) (Finset.mem_univ (i,j)))

end WeightedCalderon.Profile
end
