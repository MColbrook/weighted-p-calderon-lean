module
public import ActualLinearTangentialCommutator
public import BoundedHolderOperations
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Actual Holder readings of the CONSTRUCTED linear tangential load.
Only coefficient first jets, forcing first jets and the SAME original weak
gradient have Holder readings. No derivative of the tangent unknown is input.
Compactness constructs the needed product bounds. Codex AI; native Sobolev
commutator and attributed compact/bilinear Holder proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_scalar_product_holder_on_compact
    {X : Type*} [PseudoMetricSpace X] (K : Set X) (hK : IsCompact K)
    (f g : X → ℝ) (Cf Cg β : ℝ≥0) (hβ : 0<β)
    (hf : HolderOnWith Cf β f K) (hg : HolderOnWith Cg β g K) :
    ∃ C : ℝ≥0,HolderOnWith C β (fun x => f x*g x) K := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn hβ)
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn hβ)
  let Mf : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  let Mg : ℝ≥0 := ⟨max N 0,le_max_right _ _⟩
  let B := ContinuousLinearMap.mul ℝ ℝ
  have hBound := holderOnWith_bilinear_of_bounds B K f g Cf Cg Mf Mg β hf hg
    (fun x hx => (hM x hx).trans (le_max_left _ _))
    (fun x hx => (hN x hx).trans (le_max_left _ _))
  exact ⟨‖B‖₊*(Mf*Cg+Mg*Cf),by simpa only [B,ContinuousLinearMap.mul_apply'] using hBound⟩

theorem exists_actual_linear_tangential_holder_load
    {n : ℕ} [Fact (0<n)]
    (A : Fin n → Fin n → W^{1,∞}(HalfSpace.upper n))
    (F : Fin n → H¹(HalfSpace.upper n))
    (U : W^{2,2}(HalfSpace.upper n))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := HalfSpace.upper n))
    (hWeak : ∀ V : H10SpaceOn n (HalfSpace.upper n),
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        ∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)
    (k : Fin n) (hk : k≠PDE.Common.lastIndex (n := n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (Da : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Df G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ca Cf Cg β : ℝ≥0) (hβ : 0<β)
    (hDa : ∀ i j,HolderOnWith Ca β (Da i j) K)
    (hDf : ∀ i,HolderOnWith Cf β (Df i) K)
    (hG : ∀ j,HolderOnWith Cg β (G j) K)
    (hDaAE : ∀ i j,(wkpCoordinateCLM (singleDerivIndex n k) (A i j) :
      EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩K)] Da i j)
    (hDfAE : ∀ i,(wkpCoordinateCLM (singleDerivIndex n k) (F i) :
      EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩K)] Df i)
    (hGAE : ∀ j,(wkpCoordinateCLM (singleDerivIndex n j)
      (lowerOrderCLM (by omega : 1≤2) U) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n∩K)] G j) :
    ∃ (T : H10SpaceOn n (HalfSpace.upper n))
      (S : Fin n → DerivLp n 2 (HalfSpace.upper n)) (CS : ℝ≥0),
      (T : H¹(HalfSpace.upper n))=partialDerivCLM k U ∧
      (∀ i,(S i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n∩K)]
          fun x => Df i x-∑ j,Da i j x*G j x) ∧
      (∀ i,HolderOnWith CS β (fun x => Df i x-∑ j,Da i j x*G j x) K) ∧
      ∀ V : H10SpaceOn n (HalfSpace.upper n),
        variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
          T V=∑ i,⟪S i,derivCoordCLM i V⟫_ℝ := by
  classical
  obtain ⟨T,hT,S,hS,hEq⟩ :=
    exists_actual_linear_tangential_commutator_equation A F U hTrace hWeak k hk
  have hProducts (i j : Fin n) :=
    exists_actual_scalar_product_holder_on_compact K hK (Da i j) (G j)
      Ca Cg β hβ (hDa i j) (hG j)
  choose Cp hCp using hProducts
  let CS : ℝ≥0 := Cf+∑ i,∑ j,Cp i j
  refine ⟨T,S,CS,hT,?_,?_,hEq⟩
  · intro i
    let P (j : Fin n) : DerivLp n 2 (HalfSpace.upper n) :=
      wkpCoordinateCLM (singleDerivIndex n k) (A i j) •
        wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (by omega : 1≤2) U)
    have hμ : domainMeasure n (HalfSpace.upper n∩K)≤domainMeasure n (HalfSpace.upper n) :=
      domainMeasure_le inter_subset_left
    have hp (j : Fin n) : (P j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (HalfSpace.upper n∩K)] fun x => Da i j x*G j x := by
      have hmul := (mulLpLeft_apply_ae
        (wkpCoordinateCLM (singleDerivIndex n k) (A i j))
        (wkpCoordinateCLM (singleDerivIndex n j)
          (lowerOrderCLM (by omega : 1≤2) U))).filter_mono (ae_mono hμ)
      filter_upwards [hmul,hDaAE i j,hGAE j] with x hx hda hdu
      simpa only [mulLpLeft_apply,P,hda,hdu] using hx
    rw [hS i]
    have hsub := (Lp.coeFn_sub
      (wkpCoordinateCLM (singleDerivIndex n k) (F i)) (∑ j,P j)).filter_mono (ae_mono hμ)
    have hsum := (Lp.coeFn_finsetSum Finset.univ P).filter_mono (ae_mono hμ)
    filter_upwards [hsub,hsum,hDfAE i,ae_all_iff.mpr hp] with x hs hu hd hp
    change _=Df i x-∑ j,Da i j x*G j x
    simpa only [Pi.sub_apply,Finset.sum_apply,hd,hp] using hs.trans
      (congrArg (fun t => (wkpCoordinateCLM (singleDerivIndex n k) (F i)) x-t) hu)
  · intro i
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hd := (hDf i).dist_le hx hy
    have hp (j : Fin n) := (hCp i j).dist_le hx hy
    have hRow : (∑ j,Cp i j : ℝ≥0)≤∑ l,∑ j,Cp l j :=
      Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin n => ∑ j,Cp l j)
        (fun l _ => by positivity) (Finset.mem_univ i)
    have hCoef : (Cf : ℝ)+(∑ j,(Cp i j : ℝ))≤(CS : ℝ) := by
      dsimp only [CS]
      exact_mod_cast add_le_add (le_refl Cf) hRow
    calc
      _ = ‖(Df i x-Df i y)-∑ j,(Da i j x*G j x-Da i j y*G j y)‖ := by
        rw [Finset.sum_sub_distrib]
        congr 1
        ring
      _ ≤ ‖Df i x-Df i y‖+∑ j,‖Da i j x*G j x-Da i j y*G j y‖ :=
        (norm_sub_le _ _).trans (add_le_add (le_refl _) (norm_sum_le _ _))
      _ ≤ (Cf : ℝ)*dist x y^(β : ℝ)+∑ j,(Cp i j : ℝ)*dist x y^(β : ℝ) := by
        apply add_le_add
        · simpa only [dist_eq_norm] using hd
        · exact Finset.sum_le_sum fun j _ => by simpa only [dist_eq_norm] using hp j
      _ = ((Cf : ℝ)+∑ j,(Cp i j : ℝ))*dist x y^(β : ℝ) := by rw [←Finset.sum_mul]; ring
      _ ≤ (CS : ℝ)*dist x y^(β : ℝ) :=
        mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg dist_nonneg _)

end WeightedCalderon.CriticalRegularity
