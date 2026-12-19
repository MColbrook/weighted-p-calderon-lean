module

public import SobolevFluxModel
public import PeriodicSobolevMultiplier

/-!
# Synchronizing actual uniform Sobolev graph constructions

A finite family of independently constructed coefficient graphs admits one
positive parameter interval and one norm bound at each derivative order.
This argument changes neither the underlying functions nor any derivative row.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev

noncomputable section

variable {n : ℕ} [NeZero n]

def HasWholeTopRows {k : ℕ} (A : WholeTop n k) (f : Space n → ℝ) : Prop :=
  ∀ a : DerivIndex n k,
    ((A : WkpAmbientOn n k (⊤ : ℝ≥0∞) (Set.univ : Set (Space n))) a :
      Space n → ℝ) =ᵐ[volume] iteratedCoordinateDerivative a.toList f

theorem exists_positive_common_lower_bound {ι : Type*} [Fintype ι]
    (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ e i := by
  classical
  have hs : ∀ s : Finset ι, ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ e i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hdi⟩ := ih
      refine ⟨min (e a) d, lt_min (he a) hd, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hdi i hi)
  obtain ⟨d, hd, hdi⟩ := hs Finset.univ
  exact ⟨d, hd, fun i => hdi i (Finset.mem_univ i)⟩

theorem exists_uniform_finite_wholeTop_family
    {ι : Type*} [Fintype ι] (R : ℝ) (hR : 0 < R)
    (F : ι → (h : ℝ) → 0 < h → |h| < R → Space n → ℝ)
    (hF : ∀ i, ∃ e : ℝ, 0 < e ∧ e < R ∧ e ≤ 1 ∧ ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ e →
        ∀ hs : |h| < R, ∃ A : WholeTop n k,
          HasWholeTopRows A (F i h hh hs) ∧ ‖A‖ ≤ D) :
    ∃ e : ℝ, 0 < e ∧ e < R ∧ e ≤ 1 ∧ ∀ k : ℕ,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ e →
        ∀ hs : |h| < R, ∃ A : ι → WholeTop n k,
          (∀ i, HasWholeTopRows (A i) (F i h hh hs)) ∧ ∀ i, ‖A i‖ ≤ D := by
  classical
  choose e he heR he1 hgraph using hF
  obtain ⟨d, hd, hde⟩ := exists_positive_common_lower_bound e he
  let e0 := min d (min 1 (R / 2))
  have he0 : 0 < e0 := lt_min hd (lt_min zero_lt_one (half_pos hR))
  have he0R : e0 < R :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  have he01 : e0 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨e0, he0, he0R, he01, fun k => ?_⟩
  choose D hD hA using fun i => hgraph i k
  let D0 := ∑ i, D i
  have hD0 : 0 ≤ D0 := Finset.sum_nonneg (fun i _ => hD i)
  have hDD (i : ι) : D i ≤ D0 :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  refine ⟨D0, hD0, fun h hh hhe hs => ?_⟩
  have hhsmall (i : ι) : h ≤ e i :=
    hhe.trans ((min_le_left _ _).trans (hde i))
  choose A hrows hnorm using fun i => hA i h hh (hhsmall i) hs
  exact ⟨A, hrows, fun i => (hnorm i).trans (hDD i)⟩


end

end WeightedCalderon.Nonlinear
