module
public import ActualBoundedC2HolderAffine
public import QuantitativeC2HolderPullback
import Mathlib.Tactic
/-! Actual full C2,alpha norm controls, and a bounded fixed-chart pullback.
Every jet and seminorm is computed from the unknown C2 function itself.
The pullback constant precedes the unknown function; no third derivative
of that function is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_C2_holder_jet_bounds_of_norm {a : ℝ≥0}
    (f : ActualBoundedC2Holder (E := E) (F := F) a) :
    ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j f.1 x‖ ≤ actualC2HolderNorm f := by
  intro j hj x
  let i : Fin 3 := ⟨j,by omega⟩
  have h0 := (actualC2HolderJet f i).norm_coe_le_norm x
  change ‖iteratedFDeriv ℝ j f.1 x‖ ≤ ‖actualC2HolderJet f i‖ at h0
  have hJ : ‖actualC2HolderJet f i‖ ≤ ∑ q : Fin 3,‖actualC2HolderJet f q‖ :=
    Finset.single_le_sum (fun q _ => show 0 ≤ ‖actualC2HolderJet f q‖ from dist_nonneg)
      (Finset.mem_univ i)
  exact h0.trans (hJ.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _)))

theorem actual_C2_holder_second_holder_of_norm {a : ℝ≥0}
    (f : ActualBoundedC2Holder (E := E) (F := F) a) :
    HolderWith (Real.toNNReal (actualC2HolderNorm f)) a (iteratedFDeriv ℝ 2 f.1) := by
  apply holderOnWith_univ.mp
  apply (f.2.2.2.holderWith.holderOnWith univ).mono_const
  have h0 : (nnHolderNorm a (iteratedFDeriv ℝ 2 f.1) : ℝ) ≤ actualC2HolderNorm f := by
    exact le_add_of_nonneg_left (Finset.sum_nonneg
      (fun q _ => show 0 ≤ ‖actualC2HolderJet f q‖ from dist_nonneg))
  exact_mod_cast h0.trans_eq (Real.coe_toNNReal _ (actualC2HolderNorm_nonneg f)).symm

theorem actual_C2_holder_norm_le_of_bounds {a : ℝ≥0}
    (f : ActualBoundedC2Holder (E := E) (F := F) a) (M : ℝ≥0)
    (hCap : ∀ j ≤ 2,∀ x,‖iteratedFDeriv ℝ j f.1 x‖ ≤ (M : ℝ))
    (hTop : HolderWith M a (iteratedFDeriv ℝ 2 f.1)) :
    actualC2HolderNorm f ≤ 4*(M : ℝ) := by
  have hJ (j : Fin 3) : ‖actualC2HolderJet f j‖ ≤ (M : ℝ) :=
    (BoundedContinuousFunction.norm_le M.coe_nonneg).mpr
      (fun x => hCap j (by omega) x)
  have hSum : (∑ j : Fin 3,‖actualC2HolderJet f j‖) ≤ 3*(M : ℝ) := by
    have h : (∑ j : Fin 3,‖actualC2HolderJet f j‖) ≤ ∑ j : Fin 3,(M : ℝ) :=
      Finset.sum_le_sum (fun j _ => hJ j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
  have hH : (nnHolderNorm a (iteratedFDeriv ℝ 2 f.1) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hTop.nnholderNorm_le
  dsimp only [actualC2HolderNorm]
  linarith only [hSum,hH]

theorem exists_actual_C2_holder_pullback_norm_bound
    (g : X → E) (hg : ContDiff ℝ 2 g) (Mg Cg a : ℝ≥0) (ha : a ≤ 1)
    (hCap : ∀ j ≤ 1,∀ x,‖iteratedFDeriv ℝ j (fderiv ℝ g) x‖ ≤ (Mg : ℝ))
    (hTop : ∀ j ≤ 1,HolderWith Cg a (iteratedFDeriv ℝ j (fderiv ℝ g))) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundedC2Holder (E := E) (F := F) a,
      ∃ v : ActualBoundedC2Holder (E := X) (F := F) a,
        v.1=f.1 ∘ g ∧ actualC2HolderNorm v ≤ K*actualC2HolderNorm f := by
  obtain ⟨K,hK,hPull⟩ := exists_uniform_actual_C2_holder_pullback_constant (F := F) g hg Mg Cg a ha hCap hTop
  refine ⟨4*(K : ℝ),by positivity,?_⟩
  intro f
  let M := Real.toNNReal (actualC2HolderNorm f)
  have hM : (M : ℝ)=actualC2HolderNorm f :=
    Real.coe_toNNReal _ (actualC2HolderNorm_nonneg f)
  obtain ⟨hv,hvCap,hvTop⟩ := hPull f.1 f.2.1 M
    (by simpa only [hM] using actual_C2_holder_jet_bounds_of_norm f)
    (actual_C2_holder_second_holder_of_norm f)
  let v : ActualBoundedC2Holder (E := X) (F := F) a :=
    ⟨f.1 ∘ g,hv,fun j hj => ⟨(K*M : ℝ≥0),hvCap j hj⟩,hvTop.memHolder⟩
  refine ⟨v,rfl,?_⟩
  have hV := actual_C2_holder_norm_le_of_bounds v (K*M) hvCap hvTop
  simpa only [NNReal.coe_mul,hM,mul_assoc] using hV

end WeightedCalderon.CriticalRegularity
