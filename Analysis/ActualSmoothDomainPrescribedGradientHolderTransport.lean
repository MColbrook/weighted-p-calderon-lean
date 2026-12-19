module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic
/-! Compact C1 geometry preserves the prescribed Holder exponent.
All coefficient bounds and map Lipschitz constants are constructed from true
compact C1 data. Finite matrix multiplication of an actual Holder field after
the actual map has the SAME exponent. No transformed Holder certificate is used.
Attributed Mathlib compact-convex calculus and bounded Holder proofs are reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_holder_bound_of_compact_convex_C1
    {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiffOn ℝ 1 f K)
    (γ : ℝ≥0) (hγ : γ≤1) :
    ∃ C M : ℝ≥0,HolderOnWith C γ f K ∧ ∀ x∈K,‖f x‖≤(M : ℝ) := by
  obtain ⟨L,hL⟩ := hf.exists_lipschitzOnWith (by norm_num) hConv hK
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let M : ℝ≥0 := ⟨max b 0,le_max_right _ _⟩
  have hM (x : EuclideanSpace ℝ (Fin n)) (hx : x∈K) : ‖f x‖≤(M : ℝ) :=
    (hb x hx).trans (le_max_left _ _)
  have hLsub : LipschitzWith L (fun x : K => f x) := by
    intro x y
    exact hL x.property y.property
  have hH := holderWith_of_bounded_lipschitz (fun x : K => f x) L M γ hγ hLsub
    (fun x => hM x x.property)
  exact ⟨L+2*M,M,fun x hx y hy => hH ⟨x,hx⟩ ⟨y,hy⟩,hM⟩

theorem actual_holderOnWith_finite_sum
    {n d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin n → ℝ≥0) (γ : ℝ≥0)
    (hf : ∀ i,HolderOnWith (C i) γ (f i) S) :
    HolderOnWith (∑ i,C i) γ (fun x => ∑ i,f i x) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  calc
    ‖(∑ i,f i x)-(∑ i,f i y)‖ = ‖∑ i,(f i x-f i y)‖ := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i,‖f i x-f i y‖ := norm_sum_le _ _
    _ ≤ ∑ i,(C i : ℝ)*dist x y^(γ : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [dist_eq_norm] using (hf i).dist_le hx hy
    _ = ((∑ i,C i : ℝ≥0) : ℝ)*dist x y^(γ : ℝ) := by
      simp only [NNReal.coe_sum,Finset.sum_mul]

theorem exists_actual_holder_matrix_pullback
    {n : ℕ} (K S : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hConv : Convex ℝ K) (hS : IsCompact S)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hT : ContDiffOn ℝ 1 T K) (hMap : MapsTo T K S)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j,ContDiffOn ℝ 1 (A i j) K)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : ∀ j,HolderOnWith M γ (f j) S) :
    ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
      (fun y => ∑ j,A i j y*f j (T y)) K := by
  classical
  obtain ⟨L,hL⟩ := hT.exists_lipschitzOnWith (by norm_num) hConv hK
  have hCoeff : ∀ i j,∃ C B : ℝ≥0,
      HolderOnWith C γ (A i j) K ∧ ∀ x∈K,‖A i j x‖≤(B : ℝ) :=
    fun i j => exists_actual_holder_bound_of_compact_convex_C1
      K hK hConv (A i j) (hA i j) γ hγ1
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
      HolderOnWith (C i j) γ (fun y => A i j y*f j (T y)) K := by
    exact holderOnWith_bilinear_of_bounds (ContinuousLinearMap.mul ℝ ℝ) K
      (A i j) (fun y => f j (T y)) (CA i j) CF (BA i j) (BF j) γ
      (hCA i j) (hComp j) (hBA i j) (fun x hx => hBF j (T x) (hMap hx))
  refine ⟨∑ i,∑ j,C i j,?_⟩
  intro i
  have hSum := actual_holderOnWith_finite_sum K
    (fun j y => A i j y*f j (T y)) (C i) γ (hProduct i)
  exact hSum.mono_const (Finset.single_le_sum (f := fun j : Fin n => ∑ k,C j k)
    (fun j _ => show 0≤(∑ k,C j k : ℝ≥0) from zero_le) (Finset.mem_univ i))

end WeightedCalderon.CriticalRegularity
