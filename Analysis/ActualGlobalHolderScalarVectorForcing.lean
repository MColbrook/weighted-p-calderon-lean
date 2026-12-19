module
public import ActualCompactHolderScalarCoordinateForcing
import Mathlib.Tactic
/-! ANY bounded open domain: original scalar L2 data with a Holder reading on
the true closure construct actual full vector forcing with the SAME exponent
and the exact equation against EVERY H10 test. No ambient source extension,
source derivative or forcing certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_global_holder_scalar_vector_forcing
    {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m+1)))) (hΩ : IsOpen Ω)
    (hBound : Bornology.IsBounded Ω)
    (f0 : DerivLp (m+1) 2 Ω) (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf0 : (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] f)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : HolderOnWith M γ f (closure Ω)) :
    ∃ (F : Fin (m+1) → DerivLp (m+1) 2 Ω)
      (Fread : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ) (C : ℝ≥0),
      (∀ i,(F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] Fread i) ∧
      (∀ i,Continuous (Fread i)) ∧
      (∀ i,HolderOnWith C γ (Fread i) (closure Ω)) ∧
      ∀ V : H10SpaceOn (m+1) Ω,
        (∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)=⟪f0,baseCoordCLM V⟫_ℝ := by
  classical
  let i : Fin (m+1) := ⟨0,Nat.succ_pos m⟩
  obtain ⟨F,Fr,C,hF,hFrCont,hFr,hWeak⟩ :=
    exists_actual_compact_holder_scalar_coordinate_forcing Ω hΩ (closure Ω)
      hBound.isCompact_closure subset_closure i f0 f hf0 hγ0 hγ1 hf
  let Fs : Fin (m+1) → DerivLp (m+1) 2 Ω := fun j => if j=i then F else 0
  let fr : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ :=
    fun j => if j=i then Fr else fun _ => 0
  refine ⟨Fs,fr,C,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [Fs,fr,if_pos rfl] using hF
    · simp only [Fs,fr,if_neg hj]
      exact Lp.coeFn_zero ℝ 2 (domainMeasure (m+1) Ω)
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [fr,if_pos rfl] using hFrCont
    · simpa only [fr,if_neg hj] using
        (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin (m+1)) => (0:ℝ)))
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [fr,if_pos rfl] using hFr
    · simp only [fr,if_neg hj]
      apply actual_holderOnWith_of_norm_distance_bound
      intro x hx y hy
      simp only [sub_self,norm_zero]
      positivity
  · intro V
    calc
      (∑ j,⟪Fs j,derivCoordCLM j V⟫_ℝ)=⟪Fs i,derivCoordCLM i V⟫_ℝ := by
        apply Finset.sum_eq_single i
        · intro j hj hji
          simp only [Fs,if_neg hji,inner_zero_left]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = ⟪F,derivCoordCLM i V⟫_ℝ := by simp only [Fs,if_pos rfl]
      _ = ⟪f0,baseCoordCLM V⟫_ℝ := hWeak V

end WeightedCalderon.CriticalRegularity
