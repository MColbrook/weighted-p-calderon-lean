module

public import HalfspaceGeometricRangeDecay
public import GeometricVectorPowerRange

/-! Genuine power range decay for the all-H1 halfspace normal equation.
The positive exponent and constants precede every state, scale and amplitude.
The initial interval and forcing are quantitatively bounded, and the range
decay is proved, not supplied. Reuses the attributed PDEAtlas geometric-power
argument through GeometricVectorPowerRange. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_all_H1_power_range_decay {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ (a : ℝ≥0) (C : ℝ), 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)), P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ, 0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M lo hi amp : ℝ),
      0 < σ → 0 ≤ M → lo ≤ hi → 0 < amp → hi-lo ≤ amp → M*R ≤ amp →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        lo ≤ wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x ≤ hi) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i, ξ i*ξ i) ≤ ∑ i, ∑ j, A i j x*ξ j*ξ i) →
      (∀ i j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ‖A i j x‖ ≤ Λ*σ) →
      (∀ j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        ‖F j x‖ ≤ M*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V) =
            -(∑ j, ⟪F j, wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      ∀ r : ℝ, 0 < r → r ≤ R → ∃ d : ℝ,
        ∀ᵐ x ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict (ball P r),
          ‖wkpBaseCoordinateCLM U x-d‖ ≤ C*(r/R)^(a : ℝ)*amp := by
  classical
  obtain ⟨δ,θ,hδ,hθ,hθ1,hGeo⟩ :=
    exists_halfspace_all_H1_geometric_range_decay hq2 hq α Λ hα hΛ
  have hθ0 : 0 < θ := by linarith
  obtain ⟨a,Cp,ha,ha1,hCp,hPower⟩ :=
    exists_vector_power_range_of_geometric_range
      (X := EuclideanSpace ℝ (Fin (m+1))) (F := ℝ)
      (μ := domainMeasure (m+1) (HalfSpace.upper (m+1)))
      (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) < 1) hθ0 hθ1
  let Cd : ℝ := 1+1/(δ*θ)
  have hCd : 0 < Cd := by dsimp only [Cd]; positivity
  refine ⟨a,Cp*Cd,ha,ha1,mul_pos hCp hCd,?_⟩
  intro P hP R hR A F U σ M lo hi amp hσ hM hLH hamp hwidth hforce hRange hEll hA hF hEq
  let D : ℝ := (hi-lo)+(M*R)/(δ*θ)
  have hD : D ≤ Cd*amp := by
    have hh : (M*R)/(δ*θ) ≤ amp/(δ*θ) :=
      div_le_div_of_nonneg_right hforce (mul_pos hδ hθ0).le
    dsimp only [D,Cd]
    calc
      (hi-lo)+(M*R)/(δ*θ) ≤ amp+amp/(δ*θ) := add_le_add hwidth hh
      _ = _ := by ring
  have hdecay : ∀ j : ℕ, ∃ d : ℝ,
      ∀ᵐ x ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict
        (ball P ((1/4 : ℝ)^j*R)),
        ‖wkpBaseCoordinateCLM U x-d‖ ≤ θ^j*(Cd*amp) := by
    intro j
    obtain ⟨lj,hj,hL,hLHj,hH,hW,hB⟩ :=
      hGeo P hP R hR A F U σ M lo hi hσ hM hLH hRange hEll hA hF hEq j
    refine ⟨lj,?_⟩
    have he : (1/4 : ℝ)^j*R = R/4^j := by rw [div_pow]; ring
    rw [he,ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [hB] with x hx he
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hx he).1)]
    calc
      wkpBaseCoordinateCLM U x-lj ≤ hj-lj := sub_le_sub_right (hx he).2 _
      _ ≤ D*θ^j := hW
      _ ≤ (Cd*amp)*θ^j := mul_le_mul_of_nonneg_right hD (pow_nonneg hθ0.le _)
      _ = _ := by ring
  intro r hr hrR
  obtain ⟨d,hd⟩ := hPower (wkpBaseCoordinateCLM U) P R hR (Cd*amp)
    (mul_pos hCd hamp) hdecay r hr hrR
  refine ⟨d,?_⟩
  filter_upwards [hd] with x hx
  exact hx.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
