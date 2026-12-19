module
public import ActualFlatHolderScalarDivergenceForcing
import Mathlib.Tactic
/-! The genuine scalar-to-divergence construction as a native full vector
load. Exactly one normal component is nonzero; the all-H10 weak equation
and the prescribed Holder exponent are retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_flat_holder_scalar_vector_forcing
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (f : E→ℝ) {K γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hHolder : HolderOnWith K γ f (nativeClosedUpperBall P (4*R)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hf0 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P R → f0 x=f x) :
    ∃ (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
      (Fread : Fin (m+1) → E→ℝ) (C : ℝ≥0),
      (∀ i,(F i : E→ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] Fread i) ∧
      (∀ i,HolderOnWith C γ (Fread i) (nativeClosedUpperBall P (R/4))) ∧
      ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x∉ball P (R/4) → baseCoordCLM V x=0) →
        (∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)=⟪f0,baseCoordCLM V⟫_ℝ := by
  classical
  obtain ⟨F,Fr,C,hF,hFr,hWeak⟩ :=
    exists_actual_flat_holder_scalar_divergence_forcing
      P hP hR f hγ0 hγ1 hHolder f0 hf0
  let i := PDE.Common.lastIndex (n := m+1)
  let Fs : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    fun j => if j=i then F else 0
  let fr : Fin (m+1) → E→ℝ := fun j => if j=i then Fr else fun _ => 0
  refine ⟨Fs,fr,C,?_,?_,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [Fs,fr,if_pos rfl] using hF
    · simp only [Fs,fr,if_neg hj]
      exact Lp.coeFn_zero ℝ 2 (domainMeasure (m+1) (HalfSpace.upper (m+1)))
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [fr,if_pos rfl] using hFr
    · simp only [fr,if_neg hj]
      apply actual_holderOnWith_of_norm_distance_bound
      intro x hx y hy
      simp only [sub_self,norm_zero]
      positivity
  · intro V hV
    calc
      (∑ j,⟪Fs j,derivCoordCLM j V⟫_ℝ)=⟪Fs i,derivCoordCLM i V⟫_ℝ := by
        apply Finset.sum_eq_single i
        · intro j hj hji
          simp only [Fs,if_neg hji,inner_zero_left]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = ⟪F,derivCoordCLM i V⟫_ℝ := by simp only [Fs,if_pos rfl]
      _ = ⟪f0,baseCoordCLM V⟫_ℝ := hWeak V hV

end WeightedCalderon.CriticalRegularity
