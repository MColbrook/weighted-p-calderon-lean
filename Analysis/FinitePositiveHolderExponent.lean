module
public import HolderDerivativeComposition
public import Mathlib.Data.Finset.Max

/-! A finite family of genuine positive Holder exponents has an actual common
positive exponent below one. On true diameter-at-most-one sets, decreasing the
exponent retains the exact same Holder constant. These elementary quantitative
facts allow finite physical PDE patches to be assembled without assuming a
common exponent or silently changing the modulus.
Codex AI; Mathlib true finite minima and real-power
monotonicity are reused/attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_positive_finite_common_holder_exponent
    {I : Type*} [Fintype I] (a : I → ℝ≥0) (ha : ∀ i,0 < a i) :
    ∃ b : ℝ≥0,0 < b ∧ b < 1 ∧ ∀ i,b ≤ a i := by
  classical
  let s := insert (1/2 : ℝ≥0) (Finset.univ.image a)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  let b := s.min' hs
  have hbMem : b ∈ s := Finset.min'_mem s hs
  have hb : 0 < b := by
    rcases Finset.mem_insert.mp hbMem with he | hm
    · rw [he]
      norm_num
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
      rw [←he]
      exact ha i
  have hbHalf : b ≤ 1/2 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
  refine ⟨b,hb,hbHalf.trans_lt (by norm_num),?_⟩
  intro i
  exact Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ i,rfl⟩))

theorem actual_holderOn_decrease_exponent_of_diameter_le_one
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    (S : Set X) (f : X → F) (C a b : ℝ≥0) (hab : a ≤ b)
    (hDiameter : ∀ x ∈ S,∀ y ∈ S,dist x y ≤ 1)
    (hHolder : HolderOnWith C b f S) :
    HolderOnWith C a f S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hH : ‖f x-f y‖ ≤ (C : ℝ)*dist x y^(b : ℝ) := by
    simpa only [dist_eq_norm] using hHolder.dist_le hx hy
  have hPow : dist x y^(b : ℝ) ≤ dist x y^(a : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (hDiameter x hx y hy)
      a.coe_nonneg (by exact_mod_cast hab)
  exact hH.trans (mul_le_mul_of_nonneg_left hPow C.coe_nonneg)

end WeightedCalderon.CriticalRegularity
