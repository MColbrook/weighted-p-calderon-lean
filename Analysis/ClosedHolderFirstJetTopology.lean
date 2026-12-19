module
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! The literal closed C1,alpha first-jet norm topology, without a completeness
assumption. A reading is a continuous scalar value and continuous first-vector
jet whose gradient reading has finite actual Mathlib Holder seminorm. Distance
is EXACTLY ||f-g||_infty + ||Df-Dg||_infty + [Df-Dg]_alpha.
The two actual sup-norm projections are 1-Lipschitz. Actual smooth coefficient
and gradient identities are supplied by the subsequent coefficient realization.
This space does not postulate a PDE modulus or uniform higher coefficient jets.
Codex AI; Mathlib HolderNorm (Kexing Ying, Apache-2.0)
and actual continuous-map sup norm/order/metric proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {S E : Type*} [MetricSpace S] [CompactSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]

def ClosedHolderFirstJet (a : ℝ≥0) :=
  {j : C(S,ℝ) × C(S,E) // MemHolder a (j.2 : S → E)}

theorem memHolder_sub_actual {a : ℝ≥0} {f g : S → E}
    (hf : MemHolder a f) (hg : MemHolder a g) :
    MemHolder a (fun x => f x-g x) := by
  have he : (fun x => f x-g x)=f+(-1 : ℝ) • g := by
    ext x
    simp only [Pi.add_apply,Pi.smul_apply,neg_one_smul,Pi.neg_apply,sub_eq_add_neg]
  rw [he]
  exact hf.add (hg.smul (c := (-1 : ℝ)))

def closedHolderFirstJetNorm {a : ℝ≥0} (f : ClosedHolderFirstJet (S := S) (E := E) a) : ℝ :=
  ‖f.1.1‖+‖f.1.2‖+(nnHolderNorm a (f.1.2 : S → E) : ℝ)

def closedHolderFirstJetDifference {a : ℝ≥0}
    (f g : ClosedHolderFirstJet (S := S) (E := E) a) :
    ClosedHolderFirstJet (S := S) (E := E) a :=
  ⟨(f.1.1-g.1.1,f.1.2-g.1.2),by
    exact memHolder_sub_actual f.2 g.2⟩

def closedHolderFirstJetDistance {a : ℝ≥0}
    (f g : ClosedHolderFirstJet (S := S) (E := E) a) : ℝ :=
  ‖f.1.1-g.1.1‖+‖f.1.2-g.1.2‖+
    (nnHolderNorm a (fun x => f.1.2 x-g.1.2 x) : ℝ)

theorem closedHolderFirstJetDistance_comm {a : ℝ≥0}
    (f g : ClosedHolderFirstJet (S := S) (E := E) a) :
    closedHolderFirstJetDistance f g=closedHolderFirstJetDistance g f := by
  have he : (fun x => g.1.2 x-f.1.2 x)=
      (-1 : ℝ) • (fun x => f.1.2 x-g.1.2 x) := by
    ext x
    simp only [Pi.smul_apply,neg_one_smul]
    abel
  have hn := (memHolder_sub_actual f.2 g.2).nnHolderNorm_smul (-1 : ℝ)
  dsimp [closedHolderFirstJetDistance]
  rw [norm_sub_rev (f.1.1),norm_sub_rev (f.1.2),he,hn]
  simp

theorem closedHolderFirstJetDistance_triangle {a : ℝ≥0}
    (f g h : ClosedHolderFirstJet (S := S) (E := E) a) :
    closedHolderFirstJetDistance f h≤
      closedHolderFirstJetDistance f g+closedHolderFirstJetDistance g h := by
  have hfg := memHolder_sub_actual f.2 g.2
  have hgh := memHolder_sub_actual g.2 h.2
  have he : (fun x => f.1.2 x-h.1.2 x)=
      (fun x => f.1.2 x-g.1.2 x)+(fun x => g.1.2 x-h.1.2 x) := by
    ext x
    simp only [Pi.add_apply]
    abel
  have hh := hfg.nnHolderNorm_add_le hgh
  have hhR : (nnHolderNorm a (fun x => f.1.2 x-h.1.2 x) : ℝ)≤
      (nnHolderNorm a (fun x => f.1.2 x-g.1.2 x) : ℝ)+
      (nnHolderNorm a (fun x => g.1.2 x-h.1.2 x) : ℝ) := by
    rw [he]
    exact_mod_cast hh
  have hv : ‖f.1.1-h.1.1‖≤‖f.1.1-g.1.1‖+‖g.1.1-h.1.1‖ := by
    calc
      _ = ‖(f.1.1-g.1.1)+(g.1.1-h.1.1)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hg : ‖f.1.2-h.1.2‖≤‖f.1.2-g.1.2‖+‖g.1.2-h.1.2‖ := by
    calc
      _ = ‖(f.1.2-g.1.2)+(g.1.2-h.1.2)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  dsimp [closedHolderFirstJetDistance]
  linarith only [hv,hg,hhR]

instance closedHolderFirstJetMetricSpace (a : ℝ≥0) :
    MetricSpace (ClosedHolderFirstJet (S := S) (E := E) a) where
  dist := closedHolderFirstJetDistance
  dist_self f := by
    simp only [closedHolderFirstJetDistance,sub_self,norm_zero,zero_add]
    have he : nnHolderNorm a (fun _ : S => (0 : E))=0 := nnHolderNorm_const S a (0 : E)
    exact_mod_cast he
  dist_comm := closedHolderFirstJetDistance_comm
  dist_triangle := closedHolderFirstJetDistance_triangle
  eq_of_dist_eq_zero := by
    intro f g h
    change closedHolderFirstJetDistance f g=0 at h
    have h0 : 0≤(nnHolderNorm a (fun x => f.1.2 x-g.1.2 x) : ℝ) :=
      NNReal.coe_nonneg _
    have hv : ‖f.1.1-g.1.1‖=0 := by
      dsimp [closedHolderFirstJetDistance] at h
      linarith [norm_nonneg (f.1.1-g.1.1),norm_nonneg (f.1.2-g.1.2)]
    have hg : ‖f.1.2-g.1.2‖=0 := by
      dsimp [closedHolderFirstJetDistance] at h
      linarith [norm_nonneg (f.1.1-g.1.1),norm_nonneg (f.1.2-g.1.2)]
    exact Subtype.ext (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hv))
      (sub_eq_zero.mp (norm_eq_zero.mp hg)))

theorem closedHolderFirstJet_distance_eq_actual_norm
    (a : ℝ≥0) (f g : ClosedHolderFirstJet (S := S) (E := E) a) :
    dist f g=closedHolderFirstJetNorm (closedHolderFirstJetDifference f g) := rfl

theorem closedHolderFirstJet_value_lipschitz (a : ℝ≥0) :
    LipschitzWith 1 (fun f : ClosedHolderFirstJet (S := S) (E := E) a => f.1.1) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm]
  change ‖f.1.1-g.1.1‖≤(1 : ℝ)*closedHolderFirstJetDistance f g
  dsimp [closedHolderFirstJetDistance]
  linarith [norm_nonneg (f.1.2-g.1.2),
    (nnHolderNorm a (fun x => f.1.2 x-g.1.2 x)).coe_nonneg]

theorem closedHolderFirstJet_gradient_lipschitz (a : ℝ≥0) :
    LipschitzWith 1 (fun f : ClosedHolderFirstJet (S := S) (E := E) a => f.1.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm]
  change ‖f.1.2-g.1.2‖≤(1 : ℝ)*closedHolderFirstJetDistance f g
  dsimp [closedHolderFirstJetDistance]
  linarith [norm_nonneg (f.1.1-g.1.1),
    (nnHolderNorm a (fun x => f.1.2 x-g.1.2 x)).coe_nonneg]

end WeightedCalderon.CriticalRegularity
