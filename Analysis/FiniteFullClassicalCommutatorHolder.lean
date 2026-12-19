module
public import FiniteClassicalCommutatorHolder
/-! Finite top-jet Holder calculus retains the ORIGINAL scalar source.
The literal full differentiated load is Df_i-sum Da_ij G_j-delta_ik q.
Actual subtraction identities derive the top-jet bound, without dropping
the scalar forcing or assuming regularity of the resulting load.
Codex AI; attributed actual finite derivative/product/Holder calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_finite_sub_top_jet_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (K : Set E) (f g : E→ℝ)
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (Cf Cg a : NNReal)
    (hF : HolderOnWith Cf a (iteratedFDeriv ℝ r f) K)
    (hG : HolderOnWith Cg a (iteratedFDeriv ℝ r g) K) :
    HolderOnWith (Cf+Cg) a (iteratedFDeriv ℝ r (fun x => f x-g x)) K := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [fun_iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt,
    fun_iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt]
  have hfB : ‖iteratedFDeriv ℝ r f x-iteratedFDeriv ℝ r f y‖≤
      (Cf : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hF.dist_le hx hy
  have hgB : ‖iteratedFDeriv ℝ r g x-iteratedFDeriv ℝ r g y‖≤
      (Cg : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using hG.dist_le hx hy
  calc
    _=‖(iteratedFDeriv ℝ r f x-iteratedFDeriv ℝ r f y)-
        (iteratedFDeriv ℝ r g x-iteratedFDeriv ℝ r g y)‖ := by congr 1;abel
    _≤‖iteratedFDeriv ℝ r f x-iteratedFDeriv ℝ r f y‖+
        ‖iteratedFDeriv ℝ r g x-iteratedFDeriv ℝ r g y‖ := norm_sub_le _ _
    _≤(Cf : ℝ)*dist x y^(a : ℝ)+(Cg : ℝ)*dist x y^(a : ℝ) := add_le_add hfB hgB
    _=((Cf+Cg : NNReal) : ℝ)*dist x y^(a : ℝ) := by push_cast;ring

theorem exists_actual_finite_full_classical_commutator_top_jet_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (k : Fin n) (Da : Fin n→Fin n→E→ℝ) (Df G : Fin n→E→ℝ) (q : E→ℝ)
    (hDa : ∀ i j,ContDiff ℝ r (Da i j))
    (hDf : ∀ i,ContDiff ℝ r (Df i)) (hG : ∀ j,ContDiff ℝ r (G j))
    (hq : ContDiff ℝ r q)
    (Ca Cf Cg Cq a : NNReal) (ha : a≤1)
    (hDaTop : ∀ i j,HolderOnWith Ca a (iteratedFDeriv ℝ r (Da i j)) K)
    (hDfTop : ∀ i,HolderOnWith Cf a (iteratedFDeriv ℝ r (Df i)) K)
    (hGTop : ∀ j,HolderOnWith Cg a (iteratedFDeriv ℝ r (G j)) K)
    (hqTop : HolderOnWith Cq a (iteratedFDeriv ℝ r q) K) :
    ∃ C : NNReal,∀ i,
      ContDiff ℝ r (fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0)) ∧
      HolderOnWith C a (iteratedFDeriv ℝ r
        (fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0))) K := by
  classical
  obtain ⟨B,hB⟩ := exists_actual_finite_classical_commutator_top_jet_holder
    r K hK hConv Da Df G hDa hDf hG Ca Cf Cg a ha hDaTop hDfTop hGTop
  refine ⟨B+Cq,fun i => ?_⟩
  by_cases hi : i=k
  · simp only [if_pos hi]
    exact ⟨(hB i).1.sub hq,
      actual_finite_sub_top_jet_holder r K _ q (hB i).1 hq B Cq a (hB i).2 hqTop⟩
  · simp only [if_neg hi,sub_zero]
    exact ⟨(hB i).1,(hB i).2.mono_const (le_add_of_nonneg_right (show (0 : NNReal)≤Cq from zero_le))⟩

end WeightedCalderon.CriticalRegularity
