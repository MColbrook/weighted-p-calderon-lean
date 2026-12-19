module

public import SingularSourceProblem
public import SingularRegularLift

/-! Genuine compact smooth tests supported in the regular set belong to
the actual singular form domain. Their gradient bound and positive local
noncritical band are derived from compactness and actual continuity. No
finite-energy or test-admissibility bridge is assumed. The coefficient may
have arbitrary critical points outside the test support.
New bridge: Codex AI; actual test graph and
regular-lift integrability proofs are reused with attribution. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.SingularSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 def sourceTestGraph (D : SmoothBoundedDomain (m + 1)) (φ : SmoothTest D.carrier) :
    W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))) :=
  let ψ : testFunctionsNormed (D.carrier : Set (Space (m + 1))) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  ⟨W1pGraph.testGraphₗ (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))) ψ,
    subset_closure ⟨ψ, rfl⟩⟩

 theorem sourceTestGraph_value (D : SmoothBoundedDomain (m + 1)) (φ : SmoothTest D.carrier) :
    graphValue (Ω := D.carrier) (p := p) (sourceTestGraph D φ)
      =ᵐ[domainMeasure D.carrier] (φ : Space (m + 1) → ℝ) := by
  let ψ : testFunctionsNormed (D.carrier : Set (Space (m + 1))) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  exact W1pGraph.coeFn_fnL_testGraphₗ (p := ENNReal.ofReal p) (μ := volume) ψ

 theorem sourceTestGraph_gradient (D : SmoothBoundedDomain (m + 1)) (φ : SmoothTest D.carrier) :
    graphGradient (Ω := D.carrier) (p := p) (sourceTestGraph D φ)
      =ᵐ[domainMeasure D.carrier] gradient (φ : Space (m + 1) → ℝ) := by
  let ψ : testFunctionsNormed (D.carrier : Set (Space (m + 1))) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  exact coeFn_fullVectorGradient_testGraph (Ω := D.carrier) (p := p) ψ

 theorem exists_regular_test_gradient_bounds
    (D : SmoothBoundedDomain (m + 1)) (a : Space (m + 1) → Space (m + 1))
    (ha : ContinuousOn a (D.carrier : Set (Space (m + 1))))
    (φ : SmoothTest D.carrier)
    (hregular : ∀ x ∈ tsupport (φ : Space (m + 1) → ℝ), a x ≠ 0) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      (∀ x, ‖gradient (φ : Space (m + 1) → ℝ) x‖ ≤ B) ∧
      ∀ x, gradient (φ : Space (m + 1) → ℝ) x = 0 ∨ δ ≤ ‖a x‖ := by
  have hφ1 : ContDiff ℝ 1 (φ : Space (m + 1) → ℝ) := φ.contDiff.of_le (by simp)
  have hg : Continuous (gradient (φ : Space (m + 1) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (Space (m + 1))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hz (x : Space (m + 1)) (hx : x ∉ tsupport (φ : Space (m + 1) → ℝ)) :
      gradient (φ : Space (m + 1) → ℝ) x = 0 := by
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  obtain ⟨B0, hB0⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hg.continuousOn
  have hB : 0 < |B0| + 1 := by positivity
  have hbound (x : Space (m + 1)) : ‖gradient (φ : Space (m + 1) → ℝ) x‖ ≤ |B0| + 1 := by
    by_cases hx : x ∈ tsupport (φ : Space (m + 1) → ℝ)
    · exact (hB0 x hx).trans ((le_abs_self B0).trans (by linarith))
    · rw [hz x hx, norm_zero]
      exact hB.le
  by_cases hne : (tsupport (φ : Space (m + 1) → ℝ)).Nonempty
  · obtain ⟨x, hx, hmin⟩ := φ.hasCompactSupport.exists_isMinOn hne (ha.mono φ.tsupport_subset).norm
    refine ⟨‖a x‖, |B0| + 1, norm_pos_iff.mpr (hregular x hx), hB, hbound, ?_⟩
    intro y
    by_cases hy : y ∈ tsupport (φ : Space (m + 1) → ℝ)
    · exact Or.inr (hmin hy)
    · exact Or.inl (hz y hy)
  · refine ⟨1, |B0| + 1, zero_lt_one, hB, hbound, ?_⟩
    intro x
    exact Or.inl (hz x (fun hx => hne ⟨x, hx⟩))

 theorem regular_test_admissible
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (C : ℝ) (hC : 0 ≤ C)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : ContinuousOn a (D.carrier : Set (Space (m + 1))))
    (φ : SmoothTest D.carrier)
    (hregular : ∀ x ∈ tsupport (φ : Space (m + 1) → ℝ), a x ≠ 0) :
    SingularRecovery.IsAdmissible γ a
      (0 : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier))
        (sourceTestGraph D φ) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  obtain ⟨δ, B, hδ, hB, hb, hw⟩ := exists_regular_test_gradient_bounds D a ha φ hregular
  let G := DirichletGraph.vectorGradient (sourceTestGraph (p := p) D φ)
  have hGb : ∀ᵐ x ∂domainMeasure D.carrier, ‖G x‖ ≤ B := by
    filter_upwards [sourceTestGraph_gradient (p := p) D φ] with x hx
    exact (congrArg norm hx).le.trans (hb x)
  have hGw : ∀ᵐ x ∂domainMeasure D.carrier, G x = 0 ∨ δ ≤ ‖a x‖ := by
    filter_upwards [sourceTestGraph_gradient (p := p) D φ] with x hx
    rcases hw x with hz | hband
    · exact Or.inl (hx.trans hz)
    · exact Or.inr hband
  have h := SingularRecovery.zero_admissible_of_regular_lift C δ B hp hp2 hC hδ hB
    γ a hγm ham hγnonneg hγhi G hGb hGw
  simpa only [SingularRecovery.IsAdmissible, map_zero, add_zero, zero_add] using h

end WeightedCalderon.SingularSource

end
