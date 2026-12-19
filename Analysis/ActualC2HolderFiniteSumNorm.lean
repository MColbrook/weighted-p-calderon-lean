module
public import ActualBoundedC2HolderNorm
public import FiniteHolderSum
import Mathlib.Tactic
/-! The finite-sum triangle inequality for the FULL actual C2,alpha norm.
The same scalar/vector sum is constructed; its jets are the actual Frechet
jets by Mathlib's genuine finite differentiation theorem. No supplied jet
certificate or new regularity is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_C2_holder_finite_sum_norm_bound
    {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
    (a : ℝ≥0) (f : I → ActualBoundedC2Holder (E := E) (F := F) a) :
    ∃ v : ActualBoundedC2Holder (E := E) (F := F) a,
      v.1=(fun x => ∑ i : I,(f i).1 x) ∧
        actualC2HolderNorm v ≤ ∑ i : I,actualC2HolderNorm (f i) := by
  classical
  let u : E → F := fun x => ∑ i : I,(f i).1 x
  have hu : ContDiff ℝ 2 u := ContDiff.sum (fun i _ => (f i).2.1)
  have hJet (j : ℕ) (hj : j ≤ 2) :
      iteratedFDeriv ℝ j u=(fun x => ∑ i : I,iteratedFDeriv ℝ j (f i).1 x) := by
    funext x
    exact iteratedFDeriv_fun_sum_apply
      (fun i _ => ((f i).2.1.of_le (by exact_mod_cast hj)).contDiffAt)
  have hCap (j : ℕ) (hj : j ≤ 2) (x : E) :
      ‖iteratedFDeriv ℝ j u x‖ ≤ ∑ i : I,actualC2HolderNorm (f i) := by
    rw [hJet j hj]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum
      (fun i _ => actual_C2_holder_jet_bounds_of_norm (f i) j hj x))
  have hTop : HolderWith (∑ i : I,nnHolderNorm a (iteratedFDeriv ℝ 2 (f i).1)) a
      (iteratedFDeriv ℝ 2 u) := by
    rw [hJet 2 le_rfl]
    exact holderWith_finset_sum Finset.univ
      (fun i => iteratedFDeriv ℝ 2 (f i).1)
      (fun i => nnHolderNorm a (iteratedFDeriv ℝ 2 (f i).1)) a
      (fun i _ => (f i).2.2.2.holderWith)
  let v : ActualBoundedC2Holder (E := E) (F := F) a :=
    ⟨u,hu,fun j hj => ⟨∑ i : I,actualC2HolderNorm (f i),hCap j hj⟩,hTop.memHolder⟩
  have hBCF (j : Fin 3) :
      actualC2HolderJet v j=∑ i : I,actualC2HolderJet (f i) j := by
    apply BoundedContinuousFunction.ext
    intro x
    change iteratedFDeriv ℝ (j : ℕ) u x=(∑ i : I,actualC2HolderJet (f i) j) x
    have hEval (s : Finset I) :
        (∑ i ∈ s,actualC2HolderJet (f i) j) x=∑ i ∈ s,(actualC2HolderJet (f i) j) x := by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi,BoundedContinuousFunction.add_apply,ih]
    rw [hEval]
    exact congrFun (hJet j (by omega)) x
  have hNorm (j : Fin 3) :
      ‖actualC2HolderJet v j‖ ≤ ∑ i : I,‖actualC2HolderJet (f i) j‖ := by
    letI : NormedAddCommGroup (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (E →ᵇ E [×(j : ℕ)]→L[ℝ] F) :=
      BoundedContinuousFunction.instNormedAddCommGroup
    rw [hBCF]
    exact norm_sum_le _ _
  have hSemi : (nnHolderNorm a (iteratedFDeriv ℝ 2 v.1) : ℝ) ≤
      ∑ i : I,(nnHolderNorm a (iteratedFDeriv ℝ 2 (f i).1) : ℝ) := by
    exact_mod_cast hTop.nnholderNorm_le
  refine ⟨v,rfl,?_⟩
  dsimp only [actualC2HolderNorm]
  calc
    _≤(∑ j : Fin 3,∑ i : I,‖actualC2HolderJet (f i) j‖)+
        ∑ i : I,(nnHolderNorm a (iteratedFDeriv ℝ 2 (f i).1) : ℝ) :=
      add_le_add (Finset.sum_le_sum (fun j _ => hNorm j)) hSemi
    _=_ := by rw [Finset.sum_comm,←Finset.sum_add_distrib]

end WeightedCalderon.CriticalRegularity
