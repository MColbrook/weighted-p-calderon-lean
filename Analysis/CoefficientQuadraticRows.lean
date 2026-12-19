module

public import QuadraticListProducts
public import CoefficientExpansionCardinality
public import FiniteLpSums

/-!
# Uniform L2 bounds for true mixed quadratic chain rows

The full chain expansion, coefficient cap, product estimate and exact
single-difference invariant are combined here. Constants precede the
coefficient, state, difference and derivative word. This is a smooth
row estimate; the general nonsmooth composition theorem is separate.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} [NeZero n] {ι : Type*}

set_option maxHeartbeats 800000 in
theorem exists_quadratic_coefficient_row_bound (m Q b : ℕ) :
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
      ∀ α : List (Fin n), α.length ≤ m →
      MemLp (PDE.iteratedPartialDeriv α (coefficientProductValue C z v t)) 2 volume ∧
        lpNorm (PDE.iteratedPartialDeriv α (coefficientProductValue C z v t)) 2 volume ≤
          K₀ * A * (Z * DH + ZH * D) := by
  obtain ⟨K,hK,hproduct⟩ := exists_quadratic_derivative_list_bound
    (n := n) (l := l) (ι := ι) m (Q + m)
  let B : ℕ := 1 + l + Q + m
  let L : ℝ := ((B ^ m : ℕ) : ℝ)
  refine ⟨L * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro C hC z hz v hv hc t a hword htwo hQ hzero hext A hA hcoeff
    Z D ZH DH hZ hD hZH hDH hZ1 hDbase hDgraph hZbase hZgraph α hα
  let u := substitutionFactorInput z v
  let hu := substitutionFactorInput_contDiff z hz v hv
  let S := Z * DH + ZH * D
  have hS : 0 ≤ S := add_nonneg (mul_nonneg hZ hDH) (mul_nonneg hZH hD)
  have hT : 0 ≤ A * K * S := mul_nonneg (mul_nonneg hA hK) hS
  have hterm (s : CoefficientProductTerm n l ι)
      (hs : s ∈ coefficientDerivativeExpansion α t) :
      MemLp (coefficientProductValue C z v s) 2 volume ∧
        lpNorm (coefficientProductValue C z v s) 2 volume ≤ A * K * S := by
    obtain ⟨hw,ho,hlo,hhi,he⟩ := coefficientDerivativeExpansion_invariants α t s hs
    have hsword : s.1.length ≤ b + m := by omega
    have hsorder : factorDerivativeOrder s.2 ≤ m := by omega
    obtain ⟨hm,hn⟩ := hproduct u hu hc s.2 a
      (by omega) (by omega) hsorder (he.trans hext) Z D ZH DH
      hZ hD hZH hDH hZ1 hDbase hDgraph hZbase hZgraph
    have hmeas : AEStronglyMeasurable
        (fun x => coefficientWord s.1 C (x,z x)) volume :=
      (coefficientWord_substitution_contDiff hC hz s.1).continuous.aestronglyMeasurable
    obtain ⟨hcm,hcn⟩ := coefficient_times_derivative_list_bound
      (fun x => coefficientWord s.1 C (x,z x)) hmeas A hA
      (hcoeff s.1 hsword) u s.2 hm
    change MemLp (coefficientProductValue C z v s) 2 volume at hcm
    change lpNorm (coefficientProductValue C z v s) 2 volume ≤
      A * lpNorm (derivativeFactorProduct u s.2) 2 volume at hcn
    refine ⟨hcm,hcn.trans ?_⟩
    simpa only [mul_assoc, S] using mul_le_mul_of_nonneg_left hn hA
  obtain ⟨hsm,hsn⟩ := memLp_list_sum_and_norm_bound
    (coefficientProductValue C z v) (coefficientDerivativeExpansion α t) (A * K * S) hT hterm
  have hcount : ((coefficientDerivativeExpansion α t).length : ℝ) ≤ L := by
    have hnat := (coefficientDerivativeExpansion_length_le m Q α t hα hQ).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ 1 + l + Q + m) hα)
    dsimp only [L, B]
    exact_mod_cast hnat
  rw [iteratedPartialDeriv_coefficientProductValue C hC z hz v hv α t]
  refine ⟨hsm,hsn.trans ?_⟩
  calc
    _ ≤ L * (A * K * S) := mul_le_mul_of_nonneg_right hcount hT
    _ = L * K * A * (Z * DH + ZH * D) := by dsimp only [S]; ring


end

end WeightedCalderon.Nonlinear
