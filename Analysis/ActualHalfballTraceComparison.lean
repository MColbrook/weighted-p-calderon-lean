module
public import ActualHalfballPowerTraceError
public import HolderDerivativeComposition
import Mathlib.Tactic

/-! L2 approximation by actual boundary scalar values forces their Holder
variation. The proof compares the SAME actual field on intersecting physical
halfballs, using genuine halfball volumes, L2 integrability and quadratic
comparison. The final small-diameter Holder statement discharges the coincident
centre case by equality of its actual scalar function. No Holder certificate is
assumed. Attributed Mathlib/PDEAtlas/project geometry reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_distinct_halfball_trace_norm_sub_le
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (P Q : EuclideanSpace ℝ (Fin n))
    (hP : P ∈ HalfSpace.boundary n) (hQ : Q ∈ HalfSpace.boundary n)
    {R H γ cP cQ : ℝ} (hR : 0 < R) (hH : 0 ≤ H)
    (hne : P ≠ Q) (hNear : 2*dist P Q ≤ R)
    (hErrorP : ∀ r : ℝ,0 < r → r ≤ R →
      (⨍ x in ball P r,‖u x-cP‖^2 ∂domainMeasure n (HalfSpace.upper n)) ≤ H*r^γ)
    (hErrorQ : ∀ r : ℝ,0 < r → r ≤ R →
      (⨍ x in ball Q r,‖u x-cQ‖^2 ∂domainMeasure n (HalfSpace.upper n)) ≤ H*r^γ) :
    ‖cP-cQ‖ ≤ Real.sqrt ((2*(1+(2:ℝ)^n*(2:ℝ)^γ))*H)*dist P Q^(γ/2) := by
  let μ := domainMeasure n (HalfSpace.upper n)
  let d := dist P Q
  let D : ℝ := 2*(1+(2:ℝ)^n*(2:ℝ)^γ)
  have hd : 0 < d := dist_pos.mpr hne
  have hdR : d ≤ R := by linarith only [hNear,hd]
  have h2dR : 2*d ≤ R := hNear
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hsPos : 0 < μ.real (ball P d) :=
    native_boundary_halfball_real_volume_pos P hP hd
  have hsFinite : μ (ball P d) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball P d)) measure_ball_lt_top).ne
  have htFinite : μ (ball Q (2*d)) ≠ ∞ :=
    (lt_of_le_of_lt (Measure.restrict_le_self (s := HalfSpace.upper n)
      (μ := volume) (ball Q (2*d))) measure_ball_lt_top).ne
  have hs0 : μ (ball P d) ≠ 0 := by
    intro hz
    simp only [measureReal_def,hz,ENNReal.toReal_zero] at hsPos
    exact (lt_irrefl (0:ℝ)) hsPos
  have hsub : ball P d ⊆ ball Q (2*d) := by
    intro x hx
    change dist x Q < 2*d
    exact (dist_triangle x P Q).trans_lt (by
      have hh : dist x P < d := hx
      change dist x P+dist P Q < 2*d
      dsimp only [d] at hh ⊢
      linarith only [hh])
  have hVolume : μ.real (ball Q (2*d)) = (2:ℝ)^n*μ.real (ball P d) := by
    rw [native_boundary_halfball_real_volume_double Q hQ d,
      native_boundary_halfball_real_volume_center Q P hQ hP d]
  letI : IsFiniteMeasure (μ.restrict (ball P d)) :=
    isFiniteMeasure_restrict.mpr hsFinite
  letI : IsFiniteMeasure (μ.restrict (ball Q (2*d))) :=
    isFiniteMeasure_restrict.mpr htFinite
  have huS : MemLp (fun x => u x) 2 (μ.restrict (ball P d)) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have huT : MemLp (fun x => u x-cQ) 2 (μ.restrict (ball Q (2*d))) :=
    ((Lp.memLp u).mono_measure Measure.restrict_le_self).sub (memLp_const cQ)
  have hMono := actual_nonnegative_setAverage_le_of_volume_bound
    μ hsPos htFinite hsub hVolume.le huT.norm.integrable_sq (fun _ => sq_nonneg _)
  have hSplit := PDE.Elliptic.Regularity.Campanato.setAverage_norm_sub_sq_le
    (μ := μ) (s := ball P d) (f := fun _ => cP) (g := fun x => u x)
    (memLp_const cP) huS cQ
  rw [setAverage_const hs0 hsFinite] at hSplit
  have hReverse : (fun x => ‖cP-u x‖^2)=(fun x => ‖u x-cP‖^2) := by
    funext x
    rw [norm_sub_rev]
  rw [hReverse] at hSplit
  have hFirst := hErrorP d hd hdR
  have hSecond : (⨍ x in ball P d,‖u x-cQ‖^2 ∂μ) ≤
      (2:ℝ)^n*(H*(2*d)^γ) :=
    hMono.trans (mul_le_mul_of_nonneg_left
      (hErrorQ (2*d) (by positivity) h2dR) (by positivity))
  have hPairSq : ‖cP-cQ‖^2 ≤ D*H*d^γ := by
    calc
      _ ≤ 2*(⨍ x in ball P d,‖u x-cP‖^2 ∂μ)+
          2*(⨍ x in ball P d,‖u x-cQ‖^2 ∂μ) := hSplit
      _ ≤ 2*(H*d^γ)+2*((2:ℝ)^n*(H*(2*d)^γ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hFirst (by norm_num))
          (mul_le_mul_of_nonneg_left hSecond (by norm_num))
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
        dsimp only [D]
        ring
  have hp : (d^(γ/2))^2=d^γ := by
    rw [pow_two,← Real.rpow_add hd]
    congr 1
    ring
  have hSquare :
      (Real.sqrt (D*H)*d^(γ/2))^2=D*H*d^γ := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hD hH),hp]
  have hRight : 0 ≤ Real.sqrt (D*H)*d^(γ/2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hd.le _)
  change ‖cP-cQ‖ ≤ Real.sqrt (D*H)*d^(γ/2)
  nlinarith only [hPairSq,hSquare,hRight]

theorem actual_halfball_trace_holderOn_small_diameter
    {n : ℕ} [Fact (0 < n)] (u : DerivLp n 2 (HalfSpace.upper n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : S ⊆ HalfSpace.boundary n)
    {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H) (γ : ℝ≥0)
    (hDiameter : ∀ P ∈ S,∀ Q ∈ S,2*dist P Q ≤ R)
    (hError : ∀ P ∈ S,∀ r : ℝ,0 < r → r ≤ R →
      (⨍ x in ball P r,‖u x-g P‖^2 ∂domainMeasure n (HalfSpace.upper n)) ≤
        H*r^(γ : ℝ)) :
    HolderOnWith
      ⟨Real.sqrt ((2*(1+(2:ℝ)^n*(2:ℝ)^(γ : ℝ)))*H),Real.sqrt_nonneg _⟩
      (γ/2) g S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro P hPS Q hQS
  by_cases hPQ : P=Q
  · subst Q
    simp only [sub_self,norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  · have hh := actual_distinct_halfball_trace_norm_sub_le
      u P Q (hS hPS) (hS hQS) hR hH hPQ (hDiameter P hPS Q hQS)
      (hError P hPS) (hError Q hQS)
    change ‖g P-g Q‖ ≤ Real.sqrt ((2*(1+(2:ℝ)^n*(2:ℝ)^(γ : ℝ)))*H)*
      dist P Q^((γ/2 : ℝ≥0) : ℝ)
    simpa only [NNReal.coe_div,NNReal.coe_ofNat] using hh

end WeightedCalderon.CriticalRegularity
