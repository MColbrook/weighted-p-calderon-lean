module
public import FiniteDirectionalJetHolder
/-! One derived directional top-jet Holder constant for a finite family.
All lower budgets are proved by the actual derivative theorem; no
directional jet certificate is supplied. Codex AI, reusing the attributed
finite derivative/currying/composition proof. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_family_directional_top_jet_holder
    {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : I→E→F) (hf : ∀ i,ContDiff ℝ (r+1) (f i)) (v : I→E)
    (C a : NNReal) (ha : a≤1)
    (hTop : ∀ i,HolderOnWith C a (iteratedFDeriv ℝ (r+1) (f i)) K) :
    ∃ A : NNReal,∀ i,
      ContDiff ℝ r (fun x => fderiv ℝ (f i) x (v i)) ∧
      HolderOnWith A a (iteratedFDeriv ℝ r
        (fun x => fderiv ℝ (f i) x (v i))) K := by
  classical
  choose A hA using fun i =>
    exists_actual_finite_directional_top_jet_holder
      r K hK hConv (f i) (hf i) (v i) C a ha (hTop i)
  refine ⟨∑ i,A i,fun i => ⟨(hA i).1,?_⟩⟩
  exact (hA i).2.mono_const
    (Finset.single_le_sum (fun j _ => (show (0 : NNReal)≤A j from zero_le))
      (Finset.mem_univ i))

end WeightedCalderon.CriticalRegularity
