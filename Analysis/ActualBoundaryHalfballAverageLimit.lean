module
public import ActualNestedAverageLimit
public import NativeBoundaryHalfballVolume
public import PDE.Spaces.Sobolev.Compactness.Rellich.CellAverages
import Mathlib.Tactic

/-!
Actual L2 halfball mean-square decay constructs a true boundary average limit.
Positive halfball volume, exact doubling, every local integrability premise and
the mean-square-to-mean estimate are proved from the actual L2 class and
Euclidean reflection/Haar geometry. No boundary Lebesgue value is assumed.
Reuse: attributed pinned Mathlib Jensen, L2 integrability, geometric Cauchy and
Haar proofs, PDEAtlas finite-cell inequality (Apache 2.0), and the project's
separately reviewed genuine halfball-volume theorem. Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Module Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem native_boundary_halfball_real_volume_pos
    {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {r : ℝ} (hr : 0 < r) :
    0 < (domainMeasure n (HalfSpace.upper n)).real (ball P r) := by
  rw [native_boundary_ball_upper_real_volume P hP r]
  exact div_pos
    (ENNReal.toReal_pos (measure_ball_pos volume P hr).ne' measure_ball_lt_top.ne)
    (by norm_num)

theorem native_boundary_halfball_real_volume_double
    {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n) (r : ℝ) :
    (domainMeasure n (HalfSpace.upper n)).real (ball P (2*r)) =
      (2:ℝ)^n*(domainMeasure n (HalfSpace.upper n)).real (ball P r) := by
  rw [native_boundary_ball_upper_real_volume P hP (2*r),
    native_boundary_ball_upper_real_volume P hP r]
  have hs : volume (ball P (2*r)) =
      ENNReal.ofReal ((2:ℝ)^n)*volume (ball P r) := by
    have hh := Measure.addHaar_ball_mul_of_pos
      (volume : Measure (EuclideanSpace ℝ (Fin n))) P (by norm_num : (0:ℝ)<2) r
    rw [← Measure.addHaar_ball_center volume P r] at hh
    simpa only [finrank_euclideanSpace,Fintype.card_fin] using hh
  have hsReal : volume.real (ball P (2*r)) =
      (2:ℝ)^n*volume.real (ball P r) := by
    have hh := congrArg ENNReal.toReal hs
    simpa only [measureReal_def,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2^n)] using hh
  rw [hsReal]
  ring

theorem actual_L2_meanOscillation_le_of_meanSquare
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : Lp ℝ 2 μ) (s : Set X) (hs0 : μ s ≠ 0) (hsfinite : μ s ≠ ∞)
    {T : ℝ} (hT : 0 ≤ T)
    (hBound : (⨍ x in s,‖u x-⨍ y in s,u y ∂μ‖^2 ∂μ) ≤ T^2) :
    (⨍ x in s,‖u x-⨍ y in s,u y ∂μ‖ ∂μ) ≤ T := by
  letI : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hsfinite
  have hu : MemLp (fun x => u x) 2 (μ.restrict s) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hsmall : MemLp (fun x => u x-⨍ y in s,u y ∂μ) 2 (μ.restrict s) :=
    hu.sub (memLp_const _)
  have hJ := SobolevSpace.GraphSpace.Rellich.sq_setAverage_le_setAverage_sq
    s hs0 hsfinite (fun x => ‖u x-⨍ y in s,u y ∂μ‖)
    (MemLp.integrable (by norm_num) hsmall.norm) hsmall.norm.integrable_sq
  nlinarith only [hJ,hBound,hT]

theorem exists_actual_halfball_dyadic_limit_of_meanSquare
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P : EuclideanSpace ℝ (Fin n)) (hP : P ∈ HalfSpace.boundary n)
    {R M γ : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hcamp : ∀ r,0 < r → r ≤ R →
      (⨍ x in ball P r,
        ‖u x-⨍ y in ball P r,u y ∂domainMeasure n (HalfSpace.upper n)‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤ M*r^γ) :
    ∃ c : ℝ,
      Tendsto (fun j : ℕ => ⨍ x in ball P (R*(1/2:ℝ)^j),
        u x ∂domainMeasure n (HalfSpace.upper n)) atTop (𝓝 c) ∧
      ∀ j : ℕ,
        ‖c-⨍ x in ball P (R*(1/2:ℝ)^j),
          u x ∂domainMeasure n (HalfSpace.upper n)‖ ≤
        ((2:ℝ)^n*(Real.sqrt M*R^(γ/2)))*((1/2:ℝ)^(γ/2))^j/
          (1-(1/2:ℝ)^(γ/2)) := by
  let μ := domainMeasure n (HalfSpace.upper n)
  let δ (j : ℕ) : ℝ := R*(1/2)^j
  have hδpos (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδle (j : ℕ) : δ j ≤ R :=
    mul_le_of_le_one_right hR.le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hδsucc (j : ℕ) : 2*δ (j+1)=δ j := by
    dsimp [δ]
    rw [pow_succ]
    ring
  have hPos (j : ℕ) : 0 < μ.real (ball P (δ j)) :=
    native_boundary_halfball_real_volume_pos P hP (hδpos j)
  have hFinite (j : ℕ) : μ (ball P (δ j)) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P (δ j))) measure_ball_lt_top).ne
  have hNonzero (j : ℕ) : μ (ball P (δ j)) ≠ 0 := by
    intro hz
    have hp := hPos j
    simp only [measureReal_def,hz,ENNReal.toReal_zero] at hp
    exact (lt_irrefl (0:ℝ)) hp
  have hNest (j : ℕ) : ball P (δ (j+1)) ⊆ ball P (δ j) :=
    ball_subset_ball (by linarith [hδsucc j,hδpos (j+1)])
  have hInt (j : ℕ) : IntegrableOn (fun x => u x) (ball P (δ j)) μ :=
    integrableOn_Lp_of_measure_ne_top u (by norm_num) (hFinite j)
  have hRatio (j : ℕ) :
      μ.real (ball P (δ j)) ≤ (2:ℝ)^n*μ.real (ball P (δ (j+1))) := by
    rw [← hδsucc j,native_boundary_halfball_real_volume_double P hP (δ (j+1))]
  have hOsc (j : ℕ) :
      (⨍ x in ball P (δ j),‖u x-⨍ y in ball P (δ j),u y ∂μ‖ ∂μ) ≤
        (Real.sqrt M*R^(γ/2))*((1/2:ℝ)^(γ/2))^j := by
    have hSq : (Real.sqrt M*(δ j)^(γ/2))^2 = M*(δ j)^γ := by
      rw [mul_pow,Real.sq_sqrt hM,pow_two,← Real.rpow_add (hδpos j)]
      congr 1
      ring
    have hh := actual_L2_meanOscillation_le_of_meanSquare μ u (ball P (δ j))
      (hNonzero j) (hFinite j)
      (mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg (hδpos j).le _))
      (by rw [hSq]; exact hcamp (δ j) (hδpos j) (hδle j))
    apply hh.trans_eq
    dsimp only [δ]
    rw [Real.mul_rpow hR.le (by positivity),
      ← Real.rpow_pow_comm (by norm_num)]
    ring
  exact exists_actual_nested_average_limit μ (fun j => ball P (δ j))
    (fun x => u x) hPos hFinite hNest hInt
    ((2:ℝ)^n) (Real.sqrt M*R^(γ/2)) ((1/2:ℝ)^(γ/2))
    (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
    hRatio hOsc

end WeightedCalderon.CriticalRegularity
