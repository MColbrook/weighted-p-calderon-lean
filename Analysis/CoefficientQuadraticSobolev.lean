module

public import CoefficientQuadraticRows
public import CoefficientProductSupport

/-!
# Actual Hm graphs and uniform tame bounds for mixed quadratic terms

The output is the genuine whole-space Sobolev graph of the stated
coefficient product. Every row is identified with the corresponding
actual derivative. No graph existence or graph estimate is assumed.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} [NeZero n] {ι : Type*}

theorem exists_quadratic_coefficient_sobolev_bound (m Q b : ℕ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ (C : (ℝ^n) × (ℝ^l) → ℝ) (hC : ContDiff ℝ ∞ C)
      (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
      (v : ι → ℝ^n → ℝ) (hv : ∀ j, ContDiff ℝ ∞ (v j))
      (hc : ∀ j, HasCompactSupport (substitutionFactorInput z v j))
      (t : CoefficientProductTerm n l ι) (a : ι),
      t.1.length ≤ b → 2 ≤ t.2.length → t.2.length ≤ Q →
      factorDerivativeOrder t.2 = 0 → externalFactorLabels t.2 = [a] →
      ∀ A : ℝ, 0 ≤ A →
      (∀ w : List (Fin n ⊕ Fin l), w.length ≤ b + m →
        ∀ x, |coefficientWord w C (x,z x)| ≤ A) →
      ∀ Z D ZH DH : ℝ, 0 ≤ Z → 0 ≤ D → 0 ≤ ZH → 0 ≤ DH → Z ≤ 1 →
      lpNorm (substitutionFactorInput z v (Sum.inr a)) ∞ volume ≤ D →
      ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (substitutionFactorInput z v (Sum.inr a))
        (substitutionFactorInput_contDiff z hz v hv _) (hc _)‖ ≤ DH →
      (∀ j : Fin l, lpNorm (substitutionFactorInput z v (Sum.inl j)) ∞ volume ≤ Z) →
      (∀ j : Fin l, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (substitutionFactorInput z v (Sum.inl j))
        (substitutionFactorInput_contDiff z hz v hv _) (hc _)‖ ≤ ZH) →
      ∃ U : WkpSpaceOn n m 2 univ,
        (∀ d : DerivIndex n m, (wkpCoordinateCLM d U : ℝ^n → ℝ) =ᵐ[volume]
          PDE.iteratedPartialDeriv d.toList (coefficientProductValue C z v t)) ∧
        ‖U‖ ≤ K₀ * A * (Z * DH + ZH * D) := by
  obtain ⟨K,hK,hbound⟩ := exists_quadratic_coefficient_row_bound
    (n := n) (l := l) (ι := ι) m Q b
  let N : ℝ := Fintype.card (DerivIndex n m)
  refine ⟨N * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro C hC z hz v hv hc t a hword htwo hQ hzero hext A hA hcoeff
    Z D ZH DH hZ hD hZH hDH hZ1 hDbase hDgraph hZbase hZgraph
  have hrows := hbound C hC z hz v hv hc t a hword htwo hQ hzero hext A hA hcoeff
    Z D ZH DH hZ hD hZH hDH hZ1 hDbase hDgraph hZbase hZgraph
  let f := coefficientProductValue C z v t
  have hf : ContDiff ℝ ∞ f := coefficientProductValue_contDiff C hC z hz v hv t
  have hs : HasCompactSupport f := coefficientProductValue_hasCompactSupport C z v hc t
    (by intro he; simp only [he, List.length_nil] at htwo; omega)
  let U := mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ) f hf hs
  refine ⟨U, ?_, ?_⟩
  · intro d
    simpa only [domainMeasure, Measure.restrict_univ] using!
      mkWkpSpaceOnOfContDiff_apply_ae (k := m) (p := 2) (Ω := univ) f hf hs d
  · have hn := actual_smooth_sobolev_norm_le_card_mul_row_bound m f hf hs
      (K * A * (Z * DH + ZH * D)) (fun α hα => (hrows α hα).2)
    exact hn.trans_eq (by dsimp only [N]; ring)


end

end WeightedCalderon.Nonlinear
