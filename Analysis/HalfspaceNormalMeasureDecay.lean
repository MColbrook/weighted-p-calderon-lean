module

public import HalfspaceNormalHeight

/-! Actual radius-normalized higher-level measure recurrence for the arbitrary-H1 normal law. The genuine one-test vector energy, no-trace reflected-function Sobolev theorem and actual finite-set Lq height give the displayed q/2 power. Constants precede all radii/caps/states; no recurrence, desired norm estimate, finite ambient halfspace measure, normal trace or reflected PDE is supplied. Strict superlinearity holds when q>2. Source active-band and infinite oscillation are later. Reuse attributed actual HalfspaceNormalSobolev/Height, BallNormFactors and the proved real-power measure conversion. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling SobolevSpace.GraphSpace.DifferenceQuotient
open WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_relative_measure_decay {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2≤q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal)) (hqtop : q≠∞) :
    ∃ Cs : ℝ,0 < Cs ∧ ∀ (P : EuclideanSpace ℝ (Fin (m+1))),P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R →
      ∀ (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E),
      domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ ∞ → E ⊆ ball P R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (k H α Λ σ M : ℝ) (hk : 0 ≤ k),k ≤ H → 0 < α → 0 ≤ Λ → 0 < σ → 0 ≤ M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ E → wkpBaseCoordinateCLM U x ≤ H) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ E → k < wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ E → k < wkpBaseCoordinateCLM U x → ‖A i j x‖ ≤ Λ*σ) →
      ∀ (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      (∀ x,0 ≤ η x ∧ η x ≤ 1) → tsupport η.toFun ⊆ E →
      nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
        (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))) =
        -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U))⟫_ℝ) →
      ∀ B : ℝ,0 ≤ B → (∀ x,‖fderiv ℝ η.toFun x‖ ≤ B) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ E → k < wkpBaseCoordinateCLM U x → ‖F j x‖ ≤ M*σ) →
      ∀ h : ℝ,k<h → ∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),
      MeasurableSet O → O ⊆ E → (∀ x ∈ O,η.toFun x=1) →
      let a := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (O ∩ {x | h<wkpBaseCoordinateCLM U x})
      let e := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (E ∩ {x | k<wkpBaseCoordinateCLM U x})
      a≤(Cs^2*(2*R)^2*
        ((16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*B^2*(H-k)^2+8*(m+1)*M^2)/
          (α^2*(h-k)^2))^(q.toReal/2)*e^(q.toReal/2) := by
  obtain ⟨Cs,hCs,hSob⟩ := exists_halfspace_normal_relative_sobolev_measure_bound (m := m) hq2 hq
  refine ⟨Cs,hCs,?_⟩
  intro P hP R hR E hE hμE hEball A F U k H α Λ σ M hk hkH hα hΛ hσ hM
    hupper hEll hAnorm η hη hηE hEq B hB hD hF h hkh O hO hOE hone a e
  obtain ⟨hm,hs⟩ := hSob P hP R hR E hE hμE hEball A F U k H α Λ σ M hk hkH hα hΛ hσ hM
    hupper hEll hAnorm η hη hηE hEq B hB hD hF
  have hheight := halfspace_H1_upper_tail_measure_height_bound hq2 hqtop U k h hk hkh O hO
    (ne_top_of_le_ne_top hμE (measure_mono hOE)) η hone hm
  let B0 : ℝ := (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*(m+1)*B^2*(H-k)^2+8*(m+1)*M^2
  let D : ℝ := Cs^2*(2*R)^2*B0/α^2
  have ha : 0≤a := by dsimp only [a];positivity
  have he : 0≤e := by dsimp only [e];positivity
  have hD0 : 0≤D := by dsimp only [D,B0];positivity
  have hup := (mul_le_mul_of_nonneg_left hheight
    (mul_nonneg (sq_nonneg α) (sq_nonneg (normFactor (m+1) (2*R) q)))).trans hs
  have hfactor := ball_normFactor_sq_mul_measure (m+1) (by positivity : 0<2*R) q
    ((domainMeasure (m+1) (HalfSpace.upper (m+1))).real (O ∩ {x | h<wkpBaseCoordinateCLM U x}))
    measureReal_nonneg
  have hlhs : (α^2*(normFactor (m+1) (2*R) q)^2)*
        ((h-k)^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (O ∩ {x | h<wkpBaseCoordinateCLM U x})^(2/q.toReal))=
      α^2*((h-k)^2*a^(2/q.toReal)) := by
    dsimp only [a]
    rw [← hfactor]
    ring
  rw [hlhs] at hup
  change α^2*((h-k)^2*a^(2/q.toReal))≤Cs^2*(2*R)^2*B0*e at hup
  have hbound : (h-k)^2*a^(2/q.toReal)≤D*e := by
    calc
      _ ≤ Cs^2*(2*R)^2*B0*e/α^2 := (le_div_iff₀ (sq_pos_of_pos hα)).mpr (by
        nlinarith only [hup])
      _ = D*e := by dsimp only [D];ring
  have hq0 : q≠0 := ne_of_gt ((by norm_num : (0 : ENNReal)<2).trans_le hq2)
  have hr := superlinear_measure_bound_of_height_rpow ha he hD0 (sub_pos.mpr hkh)
    (ENNReal.toReal_pos hq0 hqtop) hbound
  simpa only [D,div_div,B0] using hr

end WeightedCalderon.CriticalRegularity
