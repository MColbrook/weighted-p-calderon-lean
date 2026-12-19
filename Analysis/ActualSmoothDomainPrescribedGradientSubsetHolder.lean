module
public import ActualSmoothDomainPrescribedGradientHolderTransport
import Mathlib.Tactic
/-! A compact convex geometry room controls Holder matrix pullback on ANY subset.
The working set need not be convex: all C1 map/matrix budgets are derived on
the containing geometry room, and only the actual image of the working set
must lie in the Holder field room. Attributed compact C1 and bounded Holder
calculus reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_holder_matrix_pullback_on_subset
    {n : ℕ} (K0 K S : Set (EuclideanSpace ℝ (Fin n)))
    (hK0 : IsCompact K0) (hConv : Convex ℝ K0) (hKK0 : K⊆K0) (hS : IsCompact S)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hT : ContDiffOn ℝ 1 T K0) (hMap : MapsTo T K S)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j,ContDiffOn ℝ 1 (A i j) K0)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : ∀ j,HolderOnWith M γ (f j) S) :
    ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
      (fun y => ∑ j,A i j y*f j (T y)) K := by
  classical
  obtain ⟨L,hL0⟩ := hT.exists_lipschitzOnWith (by norm_num) hConv hK0
  have hL := hL0.mono hKK0
  have hCoeff : ∀ i j,∃ C B : ℝ≥0,
      HolderOnWith C γ (A i j) K0 ∧ ∀ x∈K0,‖A i j x‖≤(B : ℝ) :=
    fun i j => exists_actual_holder_bound_of_compact_convex_C1
      K0 hK0 hConv (A i j) (hA i j) γ hγ1
  choose CA BA hCA hBA using hCoeff
  have hFieldBound : ∀ j,∃ B : ℝ≥0,∀ x∈S,‖f j x‖≤(B : ℝ) := by
    intro j
    obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn ((hf j).continuousOn hγ0)
    exact ⟨⟨max b 0,le_max_right _ _⟩,
      fun x hx => (hb x hx).trans (le_max_left _ _)⟩
  choose BF hBF using hFieldBound
  let CF : ℝ≥0 := M*L^(γ : ℝ)
  have hComp (j : Fin n) : HolderOnWith CF γ (fun y => f j (T y)) K := by
    simpa only [CF,mul_one,Function.comp_def] using
      (hf j).comp hL.holderOnWith hMap
  let C (i j : Fin n) : ℝ≥0 :=
    ‖ContinuousLinearMap.mul ℝ ℝ‖₊*(BA i j*CF+BF j*CA i j)
  have hProduct (i j : Fin n) :
      HolderOnWith (C i j) γ (fun y => A i j y*f j (T y)) K :=
    holderOnWith_bilinear_of_bounds (ContinuousLinearMap.mul ℝ ℝ) K
      (A i j) (fun y => f j (T y)) (CA i j) CF (BA i j) (BF j) γ
      ((hCA i j).mono hKK0) (hComp j)
      (fun x hx => hBA i j x (hKK0 hx)) (fun x hx => hBF j (T x) (hMap hx))
  refine ⟨∑ i,∑ j,C i j,?_⟩
  intro i
  have hSum := actual_holderOnWith_finite_sum K
    (fun j y => A i j y*f j (T y)) (C i) γ (hProduct i)
  exact hSum.mono_const (Finset.single_le_sum (f := fun j : Fin n => ∑ k,C j k)
    (fun j _ => show 0≤(∑ k,C j k : ℝ≥0) from zero_le) (Finset.mem_univ i))

end WeightedCalderon.CriticalRegularity
