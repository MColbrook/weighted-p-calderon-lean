module

public import HalfspaceNormalHighLevels
public import HalfspaceAffineUpperDrop

/-! The large-lower-set branch for the genuine no-trace normal equation.
Actual strip separation and a finite count derive the terminal small
upper set; genuine compact affine normalization then derives an upper
drop. All forcing thresholds precede the radius, cap, state and scale.
No initial small-upper-set or desired alternative is assumed.
Codex AI; reuses attributed native DG calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_large_lower_set_upper_drop {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ β k0 : ℝ) (hα : 0<α) (hΛ : 0≤Λ) (hβ : 0<β)
    (hk0 : 0≤k0) (hk01 : k0<1) :
    ∃ δ k1 : ℝ,0<δ ∧ k0<k1 ∧ k1<1 ∧
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M : ℝ),
      0 < σ → 0 ≤ M →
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
      M*R≤δ →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P (R/2) →
        wkpBaseCoordinateCLM U x≤k1 := by
  classical
  obtain ⟨η0,hη0,hDrop⟩ := exists_halfspace_normal_affine_small_measure_upper_drop
    (m := m) hq2 hq α Λ hα hΛ
  let η : ℝ := η0*(2 : ℝ)^(m+1)
  have hη : 0<η := by dsimp only [η];positivity
  obtain ⟨δ,k,hδ,hk0k,hk1,hδk,hHigh⟩ :=
    exists_halfspace_normal_high_level_small_measure α Λ β η k0 hα hΛ hβ hη hk0 hk01
  refine ⟨δ,(1+k)/2,hδ,by linarith only [hk0k,hk1],by linarith only [hk1],?_⟩
  intro P hP R hR A F U σ M hσ hM hupper hEll hA hF hEq hlower hMR
  have hSmall := hHigh P hP R hR A F U σ M hσ hM
    hupper hEll hA hF hEq hlower hMR
  have hupperR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      wkpBaseCoordinateCLM U x≤1 := by
    filter_upwards [hupper] with x hx he
    exact hx (ball_subset_ball (by linarith : R≤2*R) he)
  have hEllR : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      k<wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j x*ξ j*ξ i := by
    filter_upwards [hEll] with x hx he hkx
    exact hx (ball_subset_ball (by linarith : R≤2*R) he) (hk0k.trans_lt hkx)
  have hAR (i j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      k<wkpBaseCoordinateCLM U x → ‖A i j x‖≤Λ*σ := by
    filter_upwards [hA i j] with x hx he hkx
    exact hx (ball_subset_ball (by linarith : R≤2*R) he) (hk0k.trans_lt hkx)
  have hMδ : M≤(1-k)/R := (le_div_iff₀ hR).mpr (hMR.trans_eq hδk)
  have hFR (j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
      k<wkpBaseCoordinateCLM U x → ‖F j x‖≤((1-k)/R)*σ := by
    filter_upwards [hF j] with x hx he hkx
    exact (hx (ball_subset_ball (by linarith : R≤2*R) he) (hk0k.trans_lt hkx)).trans
      (mul_le_mul_of_nonneg_right hMδ hσ.le)
  have hNorm : ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (ball P R∩{x | k<wkpBaseCoordinateCLM U x})≤η0 := by
    have hh := mul_le_mul_of_nonneg_left hSmall
      (show 0≤((2*R)^(m+1))⁻¹ by positivity)
    exact hh.trans_eq (by
      dsimp only [η]
      rw [mul_pow]
      field_simp)
  exact hDrop P hP R hR A F U σ k hσ (hk0.trans hk0k) hk1
    hupperR hEllR hAR hFR hEq hNorm

end WeightedCalderon.CriticalRegularity
