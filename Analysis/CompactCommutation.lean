module

public import CompactTransverse
public import QuadraticCommutator

/-! Actual differential commutation relations of the product model. -/

@[expose] public section

namespace WeightedCalderon.CompactTest

open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem coordinateTestDerivative_commute (i j : Fin n) :
    Commute (coordinateTestDerivative (Ω := Ω) i) (coordinateTestDerivative j) := by
  change (coordinateTestDerivative i).comp (coordinateTestDerivative j) =
    (coordinateTestDerivative j).comp (coordinateTestDerivative i)
  apply LinearMap.ext
  intro φ
  exact derivative_commute _ _ φ

theorem axialPotential_other_direction (p h K : ℝ) (i j : Fin n)
    (hji : j ≠ i) (x : Space n) :
    fderiv ℝ (axialPotential p h K i) x (EuclideanSpace.basisFun (Fin n) ℝ j) = 0 := by
  rw [(axialPotential_hasFDerivAt p h K i x).fderiv]
  simp [waveCoordinate_apply, EuclideanSpace.basisFun_apply, hji.symm]

theorem coordinate_axialMultiplier_commute (p h K : ℝ) (i j : Fin n) (hji : j ≠ i) :
    Commute (coordinateTestDerivative (Ω := Ω) j) (axialMultiplier p h K i) := by
  change (coordinateTestDerivative j).comp (axialMultiplier p h K i) =
    (axialMultiplier p h K i).comp (coordinateTestDerivative j)
  apply LinearMap.ext
  intro φ
  exact derivative_multiplier_of_zero _ _ (axialPotential_contDiff p h K i)
    (axialPotential_other_direction p h K i j hji) φ

theorem coordinate_fastMultiplier_commute (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) (b j : Fin n) (hjb : j ≠ b) :
    Commute (coordinateTestDerivative (Ω := Ω) j) (fastMultiplier k hk h b) := by
  change (coordinateTestDerivative j).comp (fastMultiplier k hk h b) =
    (fastMultiplier k hk h b).comp (coordinateTestDerivative j)
  apply LinearMap.ext
  intro φ
  exact derivative_multiplier_of_zero _ _ (fastCoefficient_contDiff k hk h b)
    (fastCoefficient_direction_zero k hk h b j hjb) φ

theorem fast_axialMultiplier_commute (p h K : ℝ) (a b : Fin n)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    Commute (fastMultiplier (Ω := Ω) k hk h b) (axialMultiplier p h K a) := by
  change (fastMultiplier k hk h b).comp (axialMultiplier p h K a) =
    (axialMultiplier p h K a).comp (fastMultiplier k hk h b)
  apply LinearMap.ext
  intro φ
  exact multiplier_commute _ _ _ _ φ

theorem operator_commute_smul_left (r : ℝ) (T U : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω)
    (hTU : Commute T U) : Commute (r • T) U := by
  change (r • T) * U = U * (r • T)
  rw [smul_mul_assoc, mul_smul_comm, hTU.eq]

theorem operator_commute_sum_left {ι : Type*} (s : Finset ι)
    (T : ι → SmoothTest Ω →ₗ[ℝ] SmoothTest Ω) (U : SmoothTest Ω →ₗ[ℝ] SmoothTest Ω)
    (hTU : ∀ i ∈ s, Commute (T i) U) : Commute (∑ i ∈ s, T i) U := by
  change (∑ i ∈ s, T i) * U = U * (∑ i ∈ s, T i)
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hTU i hi).eq

theorem transverseIndices_ne_axial (a b j : Fin n) (hj : j ∈ transverseIndices a b) : j ≠ a := by
  intro hja
  subst j
  simpa [transverseIndices] using hj

theorem weightedSecond_commute_axial (p h K : ℝ) (a b j : Fin n)
    (hja : j ≠ a) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    Commute (weightedSecond (Ω := Ω) k hk h b j) (axialMultiplier p h K a) := by
  change Commute (fastMultiplier k hk h b *
    (coordinateTestDerivative j * coordinateTestDerivative j)) (axialMultiplier p h K a)
  have hd := coordinate_axialMultiplier_commute (Ω := Ω) p h K a j hja
  exact (fast_axialMultiplier_commute p h K a b k hk).mul_left (hd.mul_left hd)

theorem weightedSecond_commute_coordinate (h : ℝ) (a b j : Fin n)
    (hab : a ≠ b) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    Commute (weightedSecond (Ω := Ω) k hk h b j) (coordinateTestDerivative a) := by
  change Commute (fastMultiplier k hk h b *
    (coordinateTestDerivative j * coordinateTestDerivative j)) (coordinateTestDerivative a)
  have hd := coordinateTestDerivative_commute (Ω := Ω) j a
  exact (coordinate_fastMultiplier_commute k hk h b a hab).symm.mul_left (hd.mul_left hd)

theorem transverseDiffusion_commute_axial (p h K : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    Commute (transverseDiffusion (Ω := Ω) k hk h a b) (axialMultiplier p h K a) := by
  have hd := coordinate_axialMultiplier_commute (Ω := Ω) p h K a b hab.symm
  have hb := operator_commute_smul_left (h ^ 2) _ _ (hd.mul_left hd)
  have hs := operator_commute_sum_left (transverseIndices a b)
    (fun j => weightedSecond (Ω := Ω) k hk h b j) (axialMultiplier p h K a)
    (fun j hj => weightedSecond_commute_axial p h K a b j
      (transverseIndices_ne_axial a b j hj) k hk)
  exact hb.add_left (operator_commute_smul_left (h ^ 2) _ _ hs)

theorem transverseDiffusion_commute_coordinate (h : ℝ) (a b : Fin n) (hab : a ≠ b)
    (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
    Commute (transverseDiffusion (Ω := Ω) k hk h a b) (coordinateTestDerivative a) := by
  have hd := coordinateTestDerivative_commute (Ω := Ω) b a
  have hb := operator_commute_smul_left (h ^ 2) _ _ (hd.mul_left hd)
  have hs := operator_commute_sum_left (transverseIndices a b)
    (fun j => weightedSecond (Ω := Ω) k hk h b j) (coordinateTestDerivative a)
    (fun j _ => weightedSecond_commute_coordinate h a b j hab k hk)
  exact hb.add_left (operator_commute_smul_left (h ^ 2) _ _ hs)

end

end WeightedCalderon.CompactTest
