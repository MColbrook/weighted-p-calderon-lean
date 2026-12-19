module
public import ActualLinearTangentialHolderReadout

/-! Actual Holder calculus for the complete local linear commutator load,
including the true scalar source term. Every native reading is identified
by AE algebra; compactness derives product bounds. No regularity of the
tangent unknown is assumed. Codex AI; attributed checked bounded Holder
and native L-infinity/L2 multiplication proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_full_commutator_holder_reading
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (k : Fin n)
    (DA : Fin n → Fin n → DerivLp n ∞ Ω)
    (DF H S : Fin n → DerivLp n 2 Ω) (fbar : DerivLp n 2 Ω)
    (hS : ∀ i,S i=DF i-(∑ j,DA i j • H j)-(if i=k then fbar else 0))
    (Da : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Df G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ca Cf Cg Cq β : ℝ≥0) (hβ : 0<β)
    (hDa : ∀ i j,HolderOnWith Ca β (Da i j) K)
    (hDf : ∀ i,HolderOnWith Cf β (Df i) K)
    (hG : ∀ j,HolderOnWith Cg β (G j) K)
    (hq : HolderOnWith Cq β q K)
    (hDaAE : ∀ i j,(DA i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩K)] Da i j)
    (hDfAE : ∀ i,(DF i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩K)] Df i)
    (hGAE : ∀ j,(H j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩K)] G j)
    (hbarAE : (fbar : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (Ω∩K)] q) :
    ∃ CS : ℝ≥0,
      (∀ i,(S i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩K)]
          fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0)) ∧
      ∀ i,HolderOnWith CS β
        (fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0)) K := by
  classical
  have hProducts (i j : Fin n) :=
    exists_actual_scalar_product_holder_on_compact K hK (Da i j) (G j)
      Ca Cg β hβ (hDa i j) (hG j)
  choose Cp hCp using hProducts
  let CS : ℝ≥0 := Cf+(∑ i,∑ j,Cp i j)+Cq
  have hμ : domainMeasure n (Ω∩K)≤domainMeasure n Ω :=
    domainMeasure_le inter_subset_left
  have hOldAE (i : Fin n) :
      ((DF i-(∑ j,DA i j • H j) : DerivLp n 2 Ω) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩K)] fun x => Df i x-∑ j,Da i j x*G j x := by
    let P (j : Fin n) : DerivLp n 2 Ω := DA i j • H j
    have hp (j : Fin n) : (P j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩K)] fun x => Da i j x*G j x := by
      have hmul := (mulLpLeft_apply_ae (DA i j) (H j)).filter_mono (ae_mono hμ)
      filter_upwards [hmul,hDaAE i j,hGAE j] with x hx ha hu
      simpa only [mulLpLeft_apply,P,ha,hu] using hx
    have hsub := (Lp.coeFn_sub (DF i) (∑ j,P j)).filter_mono (ae_mono hμ)
    have hsum := (Lp.coeFn_finsetSum Finset.univ P).filter_mono (ae_mono hμ)
    filter_upwards [hsub,hsum,hDfAE i,ae_all_iff.mpr hp] with x hs hu hd hp
    simpa only [Pi.sub_apply,Finset.sum_apply,hd,hp] using hs.trans
      (congrArg (fun t => (DF i) x-t) hu)
  refine ⟨CS,?_,?_⟩
  · intro i
    rw [hS i]
    by_cases hik : i=k
    · simp only [if_pos hik]
      exact ((Lp.coeFn_sub (DF i-∑ j,DA i j • H j) fbar).filter_mono (ae_mono hμ)).trans
        ((hOldAE i).sub hbarAE)
    · simp only [if_neg hik,sub_zero]
      exact hOldAE i
  · intro i
    have hqI : HolderOnWith Cq β (fun x => if i=k then q x else 0) K := by
      by_cases hik : i=k
      · simpa only [if_pos hik] using hq
      · apply actual_holderOnWith_of_norm_distance_bound
        intro x hx y hy
        simp only [if_neg hik,sub_self,norm_zero]
        positivity
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hd := (hDf i).dist_le hx hy
    have hp (j : Fin n) := (hCp i j).dist_le hx hy
    have hqd := hqI.dist_le hx hy
    have hRow : (∑ j,Cp i j : ℝ≥0)≤∑ l,∑ j,Cp l j :=
      Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin n => ∑ j,Cp l j)
        (fun l _ => by positivity) (Finset.mem_univ i)
    have hCoef : (Cf : ℝ)+(∑ j,(Cp i j : ℝ))+(Cq : ℝ)≤(CS : ℝ) := by
      dsimp only [CS]
      exact_mod_cast add_le_add (add_le_add (le_refl Cf) hRow) (le_refl Cq)
    have hOldBound :
        ‖(Df i x-Df i y)-∑ j,(Da i j x*G j x-Da i j y*G j y)‖≤
        ((Cf : ℝ)+∑ j,(Cp i j : ℝ))*dist x y^(β : ℝ) := by
      calc
        _ ≤ ‖Df i x-Df i y‖+∑ j,‖Da i j x*G j x-Da i j y*G j y‖ :=
          (norm_sub_le _ _).trans (add_le_add (le_refl _) (norm_sum_le _ _))
        _ ≤ (Cf : ℝ)*dist x y^(β : ℝ)+∑ j,(Cp i j : ℝ)*dist x y^(β : ℝ) := by
          apply add_le_add
          · simpa only [dist_eq_norm] using hd
          · exact Finset.sum_le_sum fun j _ => by simpa only [dist_eq_norm] using hp j
        _ = _ := by rw [←Finset.sum_mul]; ring
    calc
      _ = ‖((Df i x-Df i y)-∑ j,(Da i j x*G j x-Da i j y*G j y))-
          ((if i=k then q x else 0)-(if i=k then q y else 0))‖ := by
        rw [Finset.sum_sub_distrib]
        congr 1
        ring
      _ ≤ ‖(Df i x-Df i y)-∑ j,(Da i j x*G j x-Da i j y*G j y)‖+
          ‖(if i=k then q x else 0)-(if i=k then q y else 0)‖ := norm_sub_le _ _
      _ ≤ ((Cf : ℝ)+∑ j,(Cp i j : ℝ))*dist x y^(β : ℝ)+
          (Cq : ℝ)*dist x y^(β : ℝ) :=
        add_le_add hOldBound (by simpa only [dist_eq_norm] using hqd)
      _ = ((Cf : ℝ)+(∑ j,(Cp i j : ℝ))+(Cq : ℝ))*dist x y^(β : ℝ) := by ring
      _ ≤ (CS : ℝ)*dist x y^(β : ℝ) :=
        mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg dist_nonneg _)

end WeightedCalderon.CriticalRegularity
