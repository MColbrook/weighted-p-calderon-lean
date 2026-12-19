module

public import TameListProducts
public import UniqueDifferenceFactor
public import QuadraticTameBudget

/-!
# Uniform tame L2 bound for every constructed quadratic chain term

The list length is bounded above, the total derivative order is at most m,
and the exact external-label invariant locates one difference factor.
There are at least two factors. The resulting single constant is uniform
over functions, derivative words, labels and all permitted list lengths.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff

noncomputable section

variable {n l : ℕ} [NeZero n] {ι : Type*}

theorem exists_quadratic_derivative_list_bound (m Q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (u : (Fin l ⊕ ι) → ℝ^n → ℝ)
      (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
      (fs : List (DerivativeFactor n (Fin l ⊕ ι))) (a : ι),
      2 ≤ fs.length → fs.length ≤ Q → factorDerivativeOrder fs ≤ m →
      externalFactorLabels fs = [a] →
      ∀ Z D ZH DH : ℝ, 0 ≤ Z → 0 ≤ D → 0 ≤ ZH → 0 ≤ DH → Z ≤ 1 →
      lpNorm (u (Sum.inr a)) ∞ volume ≤ D →
      ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (u (Sum.inr a)) (hu _) (hc _)‖ ≤ DH →
      (∀ j : Fin l, lpNorm (u (Sum.inl j)) ∞ volume ≤ Z) →
      (∀ j : Fin l, ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (u (Sum.inl j)) (hu _) (hc _)‖ ≤ ZH) →
      MemLp (derivativeFactorProduct u fs) 2 volume ∧
        lpNorm (derivativeFactorProduct u fs) 2 volume ≤ K * (Z * DH + ZH * D) := by
  classical
  have hex (i : Fin Q) := exists_tame_derivative_list_bound
    (n := n) (ι := Fin l ⊕ ι) m (i.val + 1) (by omega)
  choose P hP hbound using hex
  let K := ∑ i : Fin Q, P i * ((i.val + 1 : ℕ) : ℝ)
  have hK : 0 ≤ K :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hP i) (Nat.cast_nonneg _))
  refine ⟨K,hK,fun u hu hc fs a htwo hQ horder hexternal Z D ZH DH
    hZ hD hZH hDH hZ1 hDbase hDgraph hZbase hZgraph => ?_⟩
  let i : Fin Q := ⟨fs.length - 1, by omega⟩
  have hi : i.val + 1 = fs.length := by dsimp only [i]; omega
  obtain ⟨hm,hn⟩ := hbound i u hu hc fs hi.symm horder
  obtain ⟨aidx,haidx,hother⟩ := externalFactorLabels_singleton_position fs a hexternal
  letI : NeZero fs.length := ⟨by omega⟩
  have hbudget : derivativeFactorTameBudget m u hu hc fs ≤
      (fs.length : ℝ) * (Z * DH + ZH * D) := by
    apply smoothTameProductBudget_single_difference_le htwo m
      (fun j : Fin fs.length => u (fs.get j).1)
      (fun j => hu _) (fun j => hc _) aidx Z D ZH DH hZ hD hZH hDH hZ1
    · change lpNorm (u (fs.get aidx).1) ∞ volume ≤ D
      simpa only [haidx] using hDbase
    · change ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (u (fs.get aidx).1) (hu _) (hc _)‖ ≤ DH
      simpa only [haidx] using hDgraph
    · intro j hj
      obtain ⟨b,hb⟩ := hother j hj
      change lpNorm (u (fs.get j).1) ∞ volume ≤ Z
      simpa only [hb] using hZbase b
    · intro j hj
      obtain ⟨b,hb⟩ := hother j hj
      change ‖mkWkpSpaceOnOfContDiff (k := m) (p := 2) (Ω := univ)
        (u (fs.get j).1) (hu _) (hc _)‖ ≤ ZH
      simpa only [hb] using hZgraph b
  have hPK : P i * (fs.length : ℝ) ≤ K := by
    rw [← hi]
    have hpnonneg (j : Fin Q) : 0 ≤ P j * ((j.val + 1 : ℕ) : ℝ) :=
      mul_nonneg (hP j) (Nat.cast_nonneg (j.val + 1))
    exact Finset.single_le_sum (fun j _ => hpnonneg j) (Finset.mem_univ i)
  have hB : 0 ≤ Z * DH + ZH * D :=
    add_nonneg (mul_nonneg hZ hDH) (mul_nonneg hZH hD)
  refine ⟨hm,hn.trans ?_⟩
  calc
    _ ≤ P i * ((fs.length : ℝ) * (Z * DH + ZH * D)) :=
      mul_le_mul_of_nonneg_left hbudget (hP i)
    _ = (P i * (fs.length : ℝ)) * (Z * DH + ZH * D) := by ring
    _ ≤ K * (Z * DH + ZH * D) := mul_le_mul_of_nonneg_right hPK hB


end

end WeightedCalderon.Nonlinear
