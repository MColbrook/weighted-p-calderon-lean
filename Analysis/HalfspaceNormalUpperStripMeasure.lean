module

public import ScaledHalfspaceLevelSeparation
public import ExteriorBallMeasure
public import HalfspaceNormalUpperGradient
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.BallGeometry

/-! Genuine large-lower-set / upper-strip estimate for the no-trace normal law.
Actual function-only reflection level separation and the true nonsymmetric
all-H1 vector-load cutoff energy retain the nonzero forcing M*R.
One constant precedes every radius, constitutive scale, coefficient/state and
level. No reflected equation, trace, separation/energy or upper-drop estimate
is assumed. This is the finite-strip-counting input before the upper alternative.
Codex AI; attributed actual native/measure calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_upper_strip_measure_bound {m : ℕ}
    (α Λ β : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hβ : 0 < β) :
    ∃ C : ℝ,0 < C ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M k0 : ℝ),
      0 < σ → 0 ≤ M → 0 ≤ k0 →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        wkpBaseCoordinateCLM U x ≤ 1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        k0 < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        k0 < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ*σ) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball P (2*R) →
        k0 < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ M*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)=
            -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      β*R^(m+1) ≤ (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ k0}) →
      ∀ k : ℝ,k0 ≤ k → k < 1 → M*R ≤ 1-k →
      ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | (1+k)/2 ≤ wkpBaseCoordinateCLM U x}))^2 ≤
      C*R^(m+1)*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R ∩ {x | k < wkpBaseCoordinateCLM U x ∧
          wkpBaseCoordinateCLM U x < (1+k)/2}) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨S,hS,hSep⟩ := exists_scaled_halfspace_level_separation_energy (n := m+1)
  obtain ⟨G,hG,hGrad⟩ := exists_halfspace_normal_upper_gradient_height_budget α Λ hα hΛ
  let V0 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (m+1))) 1)
  have hV0 : 0 < V0 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let C : ℝ := 8*S*G*V0^3*(2 : ℝ)^(m+1)/β^2
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro P hP R hR A F U σ M k0 hσ hM hk0 hupper hEll hA hF hEq hlower k hk0k hk1 hMR
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let b : ℝ := (1+k)/2
  let H : ℝ := μ0.real (ball P R ∩ {x | b ≤ wkpBaseCoordinateCLM U x})
  let L : ℝ := μ0.real (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ k})
  let T : ℝ := μ0.real (ball P R ∩
    {x | k < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b})
  let E : ℝ := ∑ i : Fin (m+1),∫ x in ball P R ∩
    {x | k < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2 ∂μ0
  have hL : β*R^(m+1) ≤ L := by
    have hfin : μ0 (ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ k}) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
    exact hlower.trans (ENNReal.toReal_mono hfin
      (measure_mono (fun _ hx => ⟨hx.1,hx.2.trans hk0k⟩)))
  have hs := hSep P hP R hR U k b (by dsimp only [b];linarith only [hk1])
  change (b-k)^2*L^2*H^2 ≤ S*R^2*(volume.real (ball P R))^2*E*T at hs
  have hg := hGrad P R hR A F U σ M k0 hσ hM hk0 hupper hEll hA hF hEq k hk0k hk1
  have hEmono : E ≤ ∑ i : Fin (m+1),∫ x in ball P R ∩ {x | k < wkpBaseCoordinateCLM U x},
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U x)^2 ∂μ0 := by
    apply Finset.sum_le_sum
    intro i hi
    exact setIntegral_mono_set (Lp.memLp
      (wkpCoordinateCLM (singleDerivIndex (m+1) i) U)).integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => ⟨hx.1,hx.2.1⟩)
  have hMdiv : M ≤ (1-k)/R := (le_div_iff₀ hR).mpr hMR
  have hMsq : M^2 ≤ (1-k)^2/R^2 := by
    have hh := pow_le_pow_left₀ hM hMdiv 2
    simpa only [div_pow] using hh
  have hheight : (1-k)^2/R^2+M^2 ≤ 2*((1-k)^2/R^2) := by linarith only [hMsq]
  have hVolR : volume.real (ball P R)=V0*R^(m+1) := by
    have hh := WeightedCalderon.WeakProblem.euclidean_real_ball_mul P hR 1
    simpa only [mul_one,mul_comm,V0] using hh
  have hVol2R : μ0.real (ball P (2*R)) ≤ V0*2^(m+1)*R^(m+1) := by
    have hvol : volume.real (ball P (2*R))=V0*2^(m+1)*R^(m+1) := by
      have hh := WeightedCalderon.WeakProblem.euclidean_real_ball_mul P (by positivity : 0 < 2*R) 1
      simpa only [mul_one,one_mul,mul_pow,mul_assoc,mul_comm,mul_left_comm,V0] using hh
    exact (ENNReal.toReal_mono measure_ball_lt_top.ne
      (Measure.restrict_apply_le _ _)).trans_eq hvol
  have henergy : E ≤ 2*G*((1-k)^2/R^2)*(V0*2^(m+1)*R^(m+1)) := by
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hheight hG.le) hVol2R
      (show 0 ≤ μ0.real (ball P (2*R)) from measureReal_nonneg) (by positivity)
    exact (hEmono.trans hg).trans (hh.trans_eq (by ring))
  have hLowSq := pow_le_pow_left₀ (by positivity : 0 ≤ β*R^(m+1)) hL 2
  have hLeft : (b-k)^2*(β*R^(m+1))^2*H^2 ≤ (b-k)^2*L^2*H^2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLowSq (sq_nonneg (b-k))) (sq_nonneg H)
  have hRight := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left henergy
      (show 0 ≤ S*R^2*(volume.real (ball P R))^2 by positivity))
    (show 0 ≤ T from measureReal_nonneg)
  have hraw := hLeft.trans (hs.trans hRight)
  rw [hVolR] at hraw
  have hpositive : 0 < (1-k)^2*β^2*(R^(m+1))^2 := by positivity
  have hcancel : ((1-k)^2*β^2*(R^(m+1))^2)*H^2 ≤
      ((1-k)^2*β^2*(R^(m+1))^2)*(C*R^(m+1)*T) := by
    have hh := mul_le_mul_of_nonneg_left hraw (by norm_num : (0 : ℝ) ≤ 4)
    convert! hh using 1 <;> dsimp only [b,C] <;> field_simp [hR.ne',hβ.ne'] <;> ring
  exact le_of_mul_le_mul_left hcancel hpositive

end WeightedCalderon.CriticalRegularity
