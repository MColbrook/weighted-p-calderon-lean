module
public import ActualFullCommutatorHolderReading
/-! Pure actual L-infinity/L2 reading of the FULL differentiated load.
The exact scalar term is retained. This requires no Holder assumption and
no compactness or openness of the reading set. All pointwise field
equalities are proved from the genuine native products and finite sums.
Codex AI; the attributed existing full commutator AE-algebra proof is
factored for the higher native/classical Schauder association. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_L2_full_commutator_reading
    {n : ℕ} {Ω : Set (ℝ^n)} (O : Set (ℝ^n)) (k : Fin n)
    (DA : Fin n→Fin n→DerivLp n ∞ Ω)
    (DF H S : Fin n→DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hS : ∀ i,S i=DF i-(∑ j,DA i j • H j)-(if i=k then f else 0))
    (Da : Fin n→Fin n→ℝ^n→ℝ) (Df G : Fin n→ℝ^n→ℝ) (q : ℝ^n→ℝ)
    (hDaAE : ∀ i j,(DA i j : ℝ^n→ℝ)=ᵐ[domainMeasure n (Ω∩O)] Da i j)
    (hDfAE : ∀ i,(DF i : ℝ^n→ℝ)=ᵐ[domainMeasure n (Ω∩O)] Df i)
    (hGAE : ∀ j,(H j : ℝ^n→ℝ)=ᵐ[domainMeasure n (Ω∩O)] G j)
    (hbarAE : (f : ℝ^n→ℝ)=ᵐ[domainMeasure n (Ω∩O)] q) :
    ∀ i,(S i : ℝ^n→ℝ)=ᵐ[domainMeasure n (Ω∩O)]
      fun x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0) := by
  classical
  have hμ : domainMeasure n (Ω∩O)≤domainMeasure n Ω :=
    domainMeasure_le inter_subset_left
  have hOldAE (i : Fin n) :
      ((DF i-(∑ j,DA i j • H j) : DerivLp n 2 Ω) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩O)] fun x => Df i x-∑ j,Da i j x*G j x := by
    let P (j : Fin n) : DerivLp n 2 Ω := DA i j • H j
    have hp (j : Fin n) : (P j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n (Ω∩O)] fun x => Da i j x*G j x := by
      have hmul := (mulLpLeft_apply_ae (DA i j) (H j)).filter_mono (ae_mono hμ)
      filter_upwards [hmul,hDaAE i j,hGAE j] with x hx ha hu
      simpa only [mulLpLeft_apply,P,ha,hu] using hx
    have hsub := (Lp.coeFn_sub (DF i) (∑ j,P j)).filter_mono (ae_mono hμ)
    have hsum := (Lp.coeFn_finsetSum Finset.univ P).filter_mono (ae_mono hμ)
    filter_upwards [hsub,hsum,hDfAE i,ae_all_iff.mpr hp] with x hs hu hd hp
    simpa only [Pi.sub_apply,Finset.sum_apply,hd,hp] using hs.trans
      (congrArg (fun t => (DF i) x-t) hu)
  intro i
  rw [hS i]
  by_cases hik : i=k
  · simp only [if_pos hik]
    exact ((Lp.coeFn_sub (DF i-∑ j,DA i j • H j) f).filter_mono (ae_mono hμ)).trans
      ((hOldAE i).sub hbarAE)
  · simp only [if_neg hik,sub_zero]
    exact hOldAE i

end WeightedCalderon.CriticalRegularity
