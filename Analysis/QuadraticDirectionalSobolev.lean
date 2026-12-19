module

public import QuadraticIndexedTerms
public import FiniteSobolevSums

/-!
# Uniform actual Hm bound for the complete quadratic directional derivative

Every literal tensor term is included. Each coefficient-product graph
is constructed by the proved tame estimate, and the complete function
is identified with the genuine finite Sobolev graph sum.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_quadraticDirectional_sobolev_bound (m : ℕ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ (C : Fin l → Fin l → (ℝ^n) × (ℝ^l) → ℝ)
      (hC : ∀ i j, ContDiff ℝ ∞ (C i j))
      (z : ℝ^n → ℝ^l) (hz : ContDiff ℝ ∞ z)
      (d : ℝ^n → ℝ^l) (hd : ∀ a, ContDiff ℝ ∞ (fun Y => d Y a))
      (hc : ∀ j, HasCompactSupport (substitutionFactorInput z (fun a Y => d Y a) j)),
      ∀ A : ℝ, 0 ≤ A →
      (∀ i j, ∀ w : List (Fin n ⊕ Fin l), w.length ≤ m + 1 →
        ∀ x, |coefficientWord w (C i j) (x,z x)| ≤ A) →
      ∀ Z D ZH DH : ℝ, 0 ≤ Z → 0 ≤ D → 0 ≤ ZH → 0 ≤ DH → Z ≤ 1 →
      (∀ a, lpNorm (substitutionFactorInput z (fun b Y => d Y b) (Sum.inr a)) ∞ volume ≤ D) →
      (∀ a, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (substitutionFactorInput z (fun b Y => d Y b) (Sum.inr a))
        (substitutionFactorInput_contDiff z hz (fun b Y => d Y b) hd _) (hc _)‖ ≤ DH) →
      (∀ j : Fin l, lpNorm (substitutionFactorInput z (fun b Y => d Y b) (Sum.inl j)) ∞ volume ≤ Z) →
      (∀ j : Fin l, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (substitutionFactorInput z (fun b Y => d Y b) (Sum.inl j))
        (substitutionFactorInput_contDiff z hz (fun b Y => d Y b) hd _) (hc _)‖ ≤ ZH) →
      ∃ U : WkpSpaceOn n m 2 univ,
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume]
          (fun x => quadraticScalarDirectional C x (z x) (d x)) ∧
        ‖U‖ ≤ K₀ * A * (Z * DH + ZH * D) := by
  obtain ⟨K,hK,hbound⟩ := exists_quadratic_coefficient_sobolev_bound
    (n := n) (l := l) (ι := Fin l) m 3 1
  let N : ℝ := Fintype.card (QuadraticTermIndex l)
  refine ⟨N * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro C hC z hz d hd hc A hA hcoeff Z D ZH DH hZ hD hZH hDH hZ1
    hDbase hDgraph hZbase hZgraph
  let f : QuadraticTermIndex l → ℝ^n → ℝ := fun r =>
    coefficientProductValue (C r.1 r.2.1) z (fun a Y => d Y a) (quadraticIndexedTerm r)
  have hgraphs (r : QuadraticTermIndex l) :
      ∃ U : WkpSpaceOn n m 2 univ,
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) =ᵐ[volume] f r ∧
        ‖U‖ ≤ K * A * (Z * DH + ZH * D) := by
    obtain ⟨hw,hlo,hhi,ho,he⟩ := quadraticIndexedTerm_properties (n := n) r
    obtain ⟨U,hr,hn⟩ := hbound (C r.1 r.2.1) (hC _ _) z hz
      (fun a Y => d Y a) hd hc (quadraticIndexedTerm r) (quadraticIndexedDifference r)
      hw hlo hhi ho he A hA
      (fun w hlen => hcoeff r.1 r.2.1 w (by omega))
      Z D ZH DH hZ hD hZH hDH hZ1
      (hDbase _) (hDgraph _) hZbase hZgraph
    refine ⟨U, ?_, hn⟩
    simpa only [baseIndex_toList, PDE.iteratedPartialDeriv] using! hr (baseIndex n m)
  obtain ⟨U,hbase,hn⟩ := exists_actualSobolev_finite_sum_bound f
    (K * A * (Z * DH + ZH * D)) hgraphs
  refine ⟨U, ?_, hn.trans_eq (by dsimp only [N]; ring)⟩
  filter_upwards [hbase] with x hx
  rw [hx]
  exact (quadraticScalarDirectional_eq_indexed_terms C z d x).symm


end

end WeightedCalderon.Nonlinear
