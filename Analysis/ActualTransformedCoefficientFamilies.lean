module

public import TransformedTensorConstruction
public import TransformedLogGradient
public import TransformedRemainderEvaluation

/-!
# Constructed coefficients of the actual transformed linearization

Starting only from the actual finite correctors, corrected coordinates,
and smooth logarithmic weight, this theorem constructs the coefficient
families. The tensor is the true nonlinear D_Z derivative at the actual
finite ansatz. The gradient factor is the true derivative of b∘F_h⁻¹.
All coefficient jets and both actual compact-test Q norms are bounded.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n + 2))}

theorem exists_actual_transformedCoefficient_families (p : ℝ) (hp : 1 < p)
    (ell theta : Space (n + 2) × ℝ → ℝ) (C : SlowCoordinateControl 0 1 ell theta)
    (v : ℕ → Space (n + 2) × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hvp : ∀ j, IsFastPeriodic (profilePeriod p) (v j)) (M : ℕ)
    (c : Space (n + 2) → ℝ) (hc : ContDiff ℝ ∞ c)
    (K : Set (Space (n + 2))) (hK : IsCompact K) (hΩK : (Ω : Set (Space (n + 2))) ⊆ K) :
    ∃ (E : Fin (n + 2) → Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (G : Fin (n + 2) → (Space (n + 2) × ℝ) × ℝ → ℝ)
      (hE : ∀ i j, ContDiff ℝ ∞ (E i j)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (δ CQ : ℝ),
      0 < δ ∧ δ < C.radius ∧ δ ≤ 1 ∧ 0 ≤ CQ ∧
      (∀ i j, IsFastPeriodicFamily (flattenFastPeriod p) (E i j)) ∧
      (∀ i, IsFastPeriodicFamily (flattenFastPeriod p) (G i)) ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius, ∀ i j, ∀ y ∈ K,
        let x := correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall y
        let J := fderiv ℝ (correctedFlatten n p hp h ell theta) x
        fderiv ℝ (transformedFlux p (Real.exp (c x)) J.det J)
          (relativeGradient 0 h (actualRelativeAmplitude n p hp ell theta C v M h hh.ne' hsmall) y)
          (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i =
          (kappa p * Real.exp (c x)) *
            (phaseFamilyPullback 1 (fun _ => 0) (modelEntryFamily 0 1 p i j) h y +
              h * phaseFamilyPullback 1 (fun _ => 0) (E i j) h y)) ∧
      (∀ h : ℝ, ∀ hh : 0 < h, h ≤ δ → ∀ hsmall : |h| < C.radius, ∀ i, ∀ y ∈ K,
        coordinateDerivative i (fun x => c (correctedFlattenInverse n p hp ell theta C h hh.ne' hsmall x)) =ᶠ[nhds y]
          phaseFamilyPullback 1 (fun _ => 0) (G i) h) ∧
      (∀ h : ℝ, 0 < h → h ≤ δ → ∀ i j, ∀ y ∈ K,
        phaseFamilyPullback 1 (fun _ => 0) (E i j) h y =
          phaseFamilyPullback 1 (fun _ => 0) (E j i) h y) ∧
      (∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ k : ℕ, k ≤ r → ∀ is : Fin k → Fin (n + 2),
        ∀ t : Unit ⊕ (Fin (n + 2) ⊕ (Fin (n + 2) × Fin (n + 2))), ∀ y ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (phaseFamilyPullback 1 (fun _ => 0) (remainderCoefficientFamily 0 1 p E G t) h) y| ≤ B) ∧
      (∀ h : ℝ, 0 < h → h ≤ δ → ∀ φ : SmoothTest Ω,
        ‖toL2 (periodicFamilyTestRemainder 1 (remainderCoefficientFamily 0 1 p E G)
          (remainderCoefficientFamily_contDiff 0 1 p E G hE hG) h φ)‖ +
        ‖toL2 (periodicFamilyTestRemainderAdjoint 1 (remainderCoefficientFamily 0 1 p E G)
          (remainderCoefficientFamily_contDiff 0 1 p E G hE hG) h φ)‖ ≤
            h * CQ * testH2Norm h φ) := by
  classical
  obtain ⟨H, η, hη, hηR, hH, hHp, hHsym, hHtensor, hHbounds⟩ :=
    exists_actual_transformedTensor_remainder n p hp ell theta C v hv hvp M (fun x => Real.exp (c x)) K hK
  obtain ⟨G, ζ, hζ, hζR, hG, hGp, hGlocal, hGbounds⟩ :=
    exists_actual_transformedLogGradient_family n p hp ell theta C c hc K hK
  let δ : ℝ := min (η / 2) (min ζ 1)
  have hδ : 0 < δ := lt_min (half_pos hη) (lt_min hζ zero_lt_one)
  have hδη : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hδζ : δ ≤ ζ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδR : δ < C.radius := hδη.trans hηR
  obtain ⟨R, V, hR, hRp, hV, hKV, hVU, hReq⟩ :=
    exists_localized_correctedInverseRemainder n p hp ell theta C δ hδR K hK
  let Hentry (i j : Fin (n + 2)) : (Space (n + 2) × ℝ) × ℝ → ℝ :=
    fun z => H z (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i
  have hHentry (i j) : ContDiff ℝ ∞ (Hentry i j) := by
    have hrow : ContDiff ℝ ∞ (fun z => H z (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j)) :=
      hH.clm_apply contDiff_const
    convert! (waveCoordinate i).contDiff.comp hrow using 1
    funext z
    simp [Hentry]
  have hHentryp (i j) : IsFastPeriodicFamily (profilePeriod p) (Hentry i j) := by
    intro h y s
    exact congrArg (fun L : Space (n + 2) →L[ℝ] Space (n + 2) =>
      L (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i) (hHp h y s)
  let E (i j : Fin (n + 2)) := inverseComposedParametricFamily n p R (Hentry i j)
  have hE (i j) : ContDiff ℝ ∞ (E i j) := inverseComposedParametricFamily_contDiff n p R _ hR (hHentry i j)
  have hEp (i j) : IsFastPeriodicFamily (flattenFastPeriod p) (E i j) :=
    inverseComposedParametricFamily_periodic n p hp R _ hRp (hHentryp i j)
  have hEeq (h : ℝ) (hh : 0 < h) (hhδ : h ≤ δ) (hsmall : |h| < C.radius)
      (i j) (y : Space (n + 2)) (hy : y ∈ K) :
      pulledTensorRemainder n p hp ell theta C H h hh.ne' hsmall y
        (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j) i =
        phaseFamilyPullback 1 (fun _ => 0) (E i j) h y := by
    have hyV : (y, h) ∈ V := hKV ⟨hy, abs_le.mp (by rwa [abs_of_pos hh])⟩
    exact (inverseComposedParametricFamily_eventuallyEq n p hp ell theta C h hh.ne' hsmall
      R V hV hReq (Hentry i j) y hyV).eq_of_nhds
  obtain ⟨CQ, hCQ, hQnorm⟩ := exists_periodicFamilyTestRemainder_norm_bound 1
    (remainderCoefficientFamily 0 1 p E G) (remainderCoefficientFamily_contDiff 0 1 p E G hE hG)
    (flattenFastPeriod p) (flattenFastPeriod_pos p hp)
    (remainderCoefficientFamily_periodic 0 1 p hp E G hE hEp hGp) K hK hΩK
  refine ⟨E, G, hE, hG, δ, CQ, hδ, hδR, hδ1, hCQ, hEp, hGp, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh hhδ hsmall i j y hy
    dsimp only
    have hid := congrArg (fun w : Space (n + 2) => w i)
      (hHtensor h hh (hhδ.trans_lt hδη) hsmall y hy (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j))
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hid
    rw [hEeq h hh hhδ hsmall i j y hy] at hid
    rw [hid]
    congr 2
    simp [phaseFamilyPullback, approximationPhase, amplitudeFamilyAt, waveCoordinate_apply,
      leadingModelAction, modelEntryFamily, flattenTransverse_inverse_eq_model, flattenedModelCoefficient,
      EuclideanSpace.basisFun_apply, eq_comm]
    split_ifs <;> ring
  · intro h hh hhδ hsmall i y hy
    exact hGlocal h hh (hhδ.trans hδζ) hsmall i y hy
  · intro h hh hhδ i j y hy
    have hsmall : |h| < C.radius := by rw [abs_of_pos hh]; exact hhδ.trans_lt hδR
    rw [← hEeq h hh hhδ hsmall i j y hy, ← hEeq h hh hhδ hsmall j i y hy]
    have hs := hHsym h hh (hhδ.trans_lt hδη) hsmall y hy
      (EuclideanSpace.basisFun (Fin (n + 2)) ℝ i) (EuclideanSpace.basisFun (Fin (n + 2)) ℝ j)
    simpa only [EuclideanSpace.basisFun_inner] using hs
  · intro r
    obtain ⟨B, hB, hbound⟩ := remainderCoefficientFamily_uniform_scaled_bounds 0 1 p hp E G hE hG hEp hGp K hK r
    exact ⟨B, hB, fun h hh hhδ k hk is t y hy => hbound h hh.ne'
      (by rw [abs_of_pos hh]; exact hhδ.trans hδ1) k hk is t y hy⟩
  · intro h hh hhδ φ
    exact hQnorm h hh (hhδ.trans hδ1) φ

end

end WeightedCalderon.Profile
