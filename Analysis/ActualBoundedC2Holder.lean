module
public import ActualJetNormIsometries
public import ClosedHolderFirstJetTopology
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
/-! Full, not little, bounded C2,alpha maps. Jets are the ACTUAL iterated
Frechet derivatives of a C2 map, not independent certificates. The metric is
the sum of the three actual uniform jet distances and the actual Mathlib
Holder seminorm of the second-jet difference. No completion of smooth maps
is taken. Codex AI. Reuses Mathlib's bounded-map
sup norm (Gouezel et al.) and HolderNorm (Kexing Ying), Apache-2.0. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem actual_memHolder_sub {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : ℝ≥0} {f g : X → Y}
    (hf : MemHolder a f) (hg : MemHolder a g) :
    MemHolder a (fun x => f x-g x) := by
  have he : (fun x => f x-g x)=f+(-1 : ℝ) • g := by
    ext x
    simp only [Pi.add_apply,Pi.smul_apply,neg_one_smul,Pi.neg_apply,sub_eq_add_neg]
  rw [he]
  exact hf.add (hg.smul (c := (-1 : ℝ)))

def ActualBoundedC2Holder (a : ℝ≥0) :=
  {f : E → F // ContDiff ℝ 2 f ∧
    (∀ j : ℕ,j ≤ 2 → ∃ M : ℝ,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
    MemHolder a (iteratedFDeriv ℝ 2 f)}

def actualC2HolderJet {a : ℝ≥0} (f : ActualBoundedC2Holder (E := E) (F := F) a)
    (j : Fin 3) : E →ᵇ E [×(j : ℕ)]→L[ℝ] F :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedFDeriv ℝ (j : ℕ) f.1)
    (f.2.1.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.2))
    (Classical.choose (f.2.2.1 j (by omega)))
    (Classical.choose_spec (f.2.2.1 j (by omega)))

def actualC2HolderNorm {a : ℝ≥0} (f : ActualBoundedC2Holder (E := E) (F := F) a) : ℝ :=
  (∑ j : Fin 3,‖actualC2HolderJet f j‖)+(nnHolderNorm a (iteratedFDeriv ℝ 2 f.1) : ℝ)

def actualC2HolderDistance {a : ℝ≥0}
    (f g : ActualBoundedC2Holder (E := E) (F := F) a) : ℝ :=
  (∑ j : Fin 3,dist (actualC2HolderJet f j) (actualC2HolderJet g j))+
    (nnHolderNorm a (fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 g.1 x) : ℝ)

instance actualC2HolderMetric (a : ℝ≥0) :
    MetricSpace (ActualBoundedC2Holder (E := E) (F := F) a) where
  dist := actualC2HolderDistance
  dist_self f := by
    simp only [actualC2HolderDistance,dist_self,sub_self,Finset.sum_const_zero,zero_add]
    exact_mod_cast nnHolderNorm_const E a (0 : E [×2]→L[ℝ] F)
  dist_comm f g := by
    have he : (fun x => iteratedFDeriv ℝ 2 g.1 x-iteratedFDeriv ℝ 2 f.1 x)=
        (-1 : ℝ) • (fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 g.1 x) := by
      ext x
      simp only [Pi.smul_apply,neg_one_smul]
      abel
    have hn := (actual_memHolder_sub f.2.2.2 g.2.2.2).nnHolderNorm_smul (-1 : ℝ)
    dsimp only [actualC2HolderDistance]
    simp_rw [dist_comm (actualC2HolderJet f _)]
    rw [he,hn]
    simp
  dist_triangle f g h := by
    have hfg := actual_memHolder_sub f.2.2.2 g.2.2.2
    have hgh := actual_memHolder_sub g.2.2.2 h.2.2.2
    have he : (fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 h.1 x)=
        (fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 g.1 x)+
        (fun x => iteratedFDeriv ℝ 2 g.1 x-iteratedFDeriv ℝ 2 h.1 x) := by
      ext x
      simp only [Pi.add_apply]
      abel
    have hH : (nnHolderNorm a (fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 h.1 x) : ℝ) ≤
        (nnHolderNorm a (fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 g.1 x) : ℝ)+
        (nnHolderNorm a (fun x => iteratedFDeriv ℝ 2 g.1 x-iteratedFDeriv ℝ 2 h.1 x) : ℝ) := by
      rw [he]
      exact_mod_cast hfg.nnHolderNorm_add_le hgh
    have hJ : (∑ j : Fin 3,dist (actualC2HolderJet f j) (actualC2HolderJet h j)) ≤
        (∑ j : Fin 3,dist (actualC2HolderJet f j) (actualC2HolderJet g j))+
        (∑ j : Fin 3,dist (actualC2HolderJet g j) (actualC2HolderJet h j)) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      exact dist_triangle _ _ _
    dsimp only [actualC2HolderDistance]
    linarith only [hJ,hH]
  eq_of_dist_eq_zero := by
    intro f g hd
    have hsum : (∑ j : Fin 3,dist (actualC2HolderJet f j) (actualC2HolderJet g j))=0 := by
      dsimp only [actualC2HolderDistance] at hd
      have := (nnHolderNorm a (fun x => iteratedFDeriv ℝ 2 f.1 x-
        iteratedFDeriv ℝ 2 g.1 x)).coe_nonneg
      have hNN : 0 ≤ ∑ j : Fin 3,dist (actualC2HolderJet f j) (actualC2HolderJet g j) :=
        Finset.sum_nonneg (fun _ _ => dist_nonneg)
      linarith only [hd,this,hNN]
    have h0 : actualC2HolderJet f 0=actualC2HolderJet g 0 := by
      apply eq_of_dist_eq_zero
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun (j : Fin 3) _ => dist_nonneg
          (x := actualC2HolderJet f j) (y := actualC2HolderJet g j))).mp hsum 0 (Finset.mem_univ _)
    apply Subtype.ext
    funext x
    have hx := congrArg (fun q : E →ᵇ E [×0]→L[ℝ] F => q x) h0
    change iteratedFDeriv ℝ 0 f.1 x=iteratedFDeriv ℝ 0 g.1 x at hx
    apply (continuousMultilinearCurryFin0 ℝ E F).symm.injective
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def] using hx

end WeightedCalderon.CriticalRegularity
