module

public import HalfspaceBoundaryBallVolume

/-! A median argument contracts the range of the actual all-H1 normal equation.
The opposite scalar is a genuine compact affine Sobolev state with its exact
global load correction. The correction vanishes on the window; no reflected
equation or global constant Sobolev state is assumed. Codex AI.
Reuses the proved halfspace large-lower-set theorem and Mathlib measure algebra. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_all_H1_unit_range_contraction {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (α Λ : ℝ) (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ δ k : ℝ, 0 < δ ∧ 1/2 < k ∧ k < 1 ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)), P ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ, 0 < R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ M : ℝ),
      0 < σ → 0 ≤ M →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (2*R) →
        0 ≤ wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x ≤ 1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (2*R) →
        ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i, ξ i*ξ i) ≤ ∑ i, ∑ j, A i j x*ξ j*ξ i) →
      (∀ i j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (2*R) →
        ‖A i j x‖ ≤ Λ*σ) →
      (∀ j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (2*R) →
        ‖F j x‖ ≤ M*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V) =
            -(∑ j, ⟪F j, wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      M*R ≤ δ →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (R/2) →
        wkpBaseCoordinateCLM U x ≤ k) ∨
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P (R/2) →
        1-k ≤ wkpBaseCoordinateCLM U x) := by
  classical
  obtain ⟨β, hβ, hvol⟩ := exists_halfspace_boundary_ball_volume_lower_bound (m := m)
  obtain ⟨δ,k,hδ,hk,hk1,hDrop⟩ :=
    exists_halfspace_normal_large_lower_set_upper_drop hq2 hq α Λ β (1/2)
      hα hΛ hβ (by norm_num) (by norm_num)
  obtain ⟨D,hD,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
  refine ⟨δ,k,hδ,hk,hk1,?_⟩
  intro P hP R hR A F U σ M hσ hM hRange hEll hA hF hEq hMR
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let L := ball P R ∩ {x | wkpBaseCoordinateCLM U x ≤ (1/2 : ℝ)}
  let T := ball P R ∩ {x | (1/2 : ℝ) ≤ wkpBaseCoordinateCLM U x}
  have hcover : L ∪ T = ball P R := by
    ext x
    simp only [L,T,mem_union,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro hx; rcases hx with h | h <;> exact h.1
    · intro hx
      rcases le_total (wkpBaseCoordinateCLM U x) (1/2 : ℝ) with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have hsum : 2*β*R^(m+1) ≤ μ.real L+μ.real T := by
    exact (hvol P hP R hR).trans
      (by simpa only [hcover] using (measureReal_union_le (μ := μ) L T))
  by_cases hlower : β*R^(m+1) ≤ μ.real L
  · left
    exact hDrop P hP R hR A F U σ M hσ hM
      (by filter_upwards [hRange] with x hx he; exact (hx he).2)
      (by filter_upwards [hEll] with x hx he _; exact hx he)
      (fun i j => by filter_upwards [hA i j] with x hx he _; exact hx he)
      (fun j => by filter_upwards [hF j] with x hx he _; exact hx he)
      hEq hlower hMR
  · right
    have hlarge : β*R^(m+1) ≤ μ.real T := by linarith
    obtain ⟨η,hη,hone,hη01,hηD⟩ := hCutoff P (2*R) (4*R) (by positivity) (by linarith)
    let H := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let V := (-1 : ℝ) • (U-(1 : ℝ) • H)
    let Fv := nativeAffineEquationLoad A F H 1 (-1)
    obtain ⟨hb,hl⟩ := halfspace_test_affine_normalization_core (ball P (2*R)) isOpen_ball η
      (fun x hx => hone x (ball_subset_closedBall hx)) A F U 1 (-1)
    change (∀ᵐ x ∂μ, x ∈ ball P (2*R) →
      wkpBaseCoordinateCLM V x = -1*(wkpBaseCoordinateCLM U x-1)) at hb
    have hvupper : ∀ᵐ x ∂μ, x ∈ ball P (2*R) → wkpBaseCoordinateCLM V x ≤ 1 := by
      filter_upwards [hb,hRange] with x hbx hu hx
      rw [hbx hx]
      linarith [(hu hx).1]
    have hvF (j) : ∀ᵐ x ∂μ, x ∈ ball P (2*R) →
        (1/2 : ℝ) < wkpBaseCoordinateCLM V x → ‖Fv j x‖ ≤ M*σ := by
      filter_upwards [hl j,hF j] with x hj hf hx _
      rw [show Fv j x = -1*F j x from hj hx]
      simpa only [norm_mul, norm_neg, norm_one, one_mul] using hf hx
    have hsets : (ball P R ∩ {x | wkpBaseCoordinateCLM V x ≤ (1/2 : ℝ)}) =ᵐ[μ] T := by
      filter_upwards [hb] with x hh
      apply propext
      constructor
      · intro hx
        refine ⟨hx.1,?_⟩
        have he := hh (ball_subset_ball (by linarith : R ≤ 2*R) hx.1)
        change (1/2 : ℝ) ≤ wkpBaseCoordinateCLM U x
        have hv : wkpBaseCoordinateCLM V x ≤ (1/2 : ℝ) := hx.2
        linarith only [he,hv]
      · intro hx
        refine ⟨hx.1,?_⟩
        have he := hh (ball_subset_ball (by linarith : R ≤ 2*R) hx.1)
        change wkpBaseCoordinateCLM V x ≤ (1/2 : ℝ)
        have hu : (1/2 : ℝ) ≤ wkpBaseCoordinateCLM U x := hx.2
        linarith only [he,hu]
    have hvlarge : β*R^(m+1) ≤ μ.real
        (ball P R ∩ {x | wkpBaseCoordinateCLM V x ≤ (1/2 : ℝ)}) := by
      rw [measureReal_congr hsets]
      exact hlarge
    have hvdrop := hDrop P hP R hR A Fv V σ M hσ hM hvupper
      (by filter_upwards [hEll] with x hx he _; exact hx he)
      (fun i j => by filter_upwards [hA i j] with x hx he _; exact hx he)
      hvF (native_all_H1_vector_equation_affine A F U H hEq 1 (-1)) hvlarge hMR
    filter_upwards [hb,hvdrop] with x hbx hx he
    have he2 := hbx (ball_subset_ball (by linarith : R/2 ≤ 2*R) he)
    linarith [hx he]

end WeightedCalderon.CriticalRegularity
