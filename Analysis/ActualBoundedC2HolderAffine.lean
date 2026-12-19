module
public import ActualBoundedC2Holder
import Mathlib.Tactic
/-! Actual affine lines in the FULL bounded C2,alpha space. Both the
uniform jet terms and the true second-jet Holder seminorm scale exactly.
No smooth-density or little-Holder assumption is used.
Codex AI; Mathlib actual derivative linearity,
bounded-map sup norm and HolderNorm proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped NNReal BoundedContinuousFunction Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def actualC2HolderAffine {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) (t : ℝ) :
    ActualBoundedC2Holder (E := E) (F := F) a := by
  unfold ActualBoundedC2Holder at f h ⊢
  refine ⟨f.1+t • h.1,f.2.1.add (h.2.1.const_smul t),?_,?_⟩
  · intro j hj
    obtain ⟨Mf,hMf⟩ := f.2.2.1 j hj
    obtain ⟨Mh,hMh⟩ := h.2.2.1 j hj
    refine ⟨Mf+‖t‖*Mh,fun x => ?_⟩
    rw [iteratedFDeriv_add_apply (i := j) (f := f.1) (g := t • h.1) (f.2.1.of_le (by exact_mod_cast hj)).contDiffAt
      ((h.2.1.const_smul t).of_le (by exact_mod_cast hj)).contDiffAt,
      iteratedFDeriv_const_smul_apply (i := j) (a := t) (h.2.1.of_le (by exact_mod_cast hj)).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add (hMf x) (by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hMh x) (norm_nonneg t)))
  · have he : iteratedFDeriv ℝ 2 (f.1+t • h.1)=
        iteratedFDeriv ℝ 2 f.1+t • iteratedFDeriv ℝ 2 h.1 := by
      funext x
      rw [iteratedFDeriv_add_apply (i := 2) (f := f.1) (g := t • h.1)
        f.2.1.contDiffAt (h.2.1.const_smul t).contDiffAt,
        iteratedFDeriv_const_smul_apply (i := 2) (a := t) h.2.1.contDiffAt]
      rfl
    rw [he]
    exact f.2.2.2.add (h.2.2.2.smul (c := t))

theorem actualC2HolderAffine_jet_difference {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) (t s : ℝ) (j : Fin 3) :
    actualC2HolderJet (actualC2HolderAffine f h t) j-
      actualC2HolderJet (actualC2HolderAffine f h s) j=
        (t-s) • actualC2HolderJet h j := by
  unfold ActualBoundedC2Holder at f h
  apply BoundedContinuousFunction.ext
  intro x
  change iteratedFDeriv ℝ (j : ℕ) (f.1+t • h.1) x-
    iteratedFDeriv ℝ (j : ℕ) (f.1+s • h.1) x=
      (t-s) • iteratedFDeriv ℝ (j : ℕ) h.1 x
  have hj : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
  rw [iteratedFDeriv_add_apply (i := (j : ℕ)) (f := f.1) (g := t • h.1) (f.2.1.of_le hj).contDiffAt
        ((h.2.1.const_smul t).of_le hj).contDiffAt,
      iteratedFDeriv_add_apply (i := (j : ℕ)) (f := f.1) (g := s • h.1) (f.2.1.of_le hj).contDiffAt
        ((h.2.1.const_smul s).of_le hj).contDiffAt,
      iteratedFDeriv_const_smul_apply (i := (j : ℕ)) (h.2.1.of_le hj).contDiffAt,
      iteratedFDeriv_const_smul_apply (i := (j : ℕ)) (h.2.1.of_le hj).contDiffAt]
  module

theorem actualC2HolderNorm_nonneg {a : ℝ≥0}
    (f : ActualBoundedC2Holder (E := E) (F := F) a) :
    0 ≤ actualC2HolderNorm f :=
  add_nonneg (Finset.sum_nonneg (fun j _ =>
    show 0 ≤ ‖actualC2HolderJet f j‖ from dist_nonneg)) (NNReal.coe_nonneg _)

theorem actualC2HolderAffine_distance {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) (t s : ℝ) :
    dist (actualC2HolderAffine f h t) (actualC2HolderAffine f h s)=
      ‖t-s‖*actualC2HolderNorm h := by
  have he : (fun x => iteratedFDeriv ℝ 2 (actualC2HolderAffine f h t).1 x-
      iteratedFDeriv ℝ 2 (actualC2HolderAffine f h s).1 x)=
      (t-s) • iteratedFDeriv ℝ 2 h.1 := by
    funext x
    have hx := congrArg (fun q : E →ᵇ E [×2]→L[ℝ] F => q x)
      (actualC2HolderAffine_jet_difference f h t s (2 : Fin 3))
    exact hx
  have hJ (j : Fin 3) :
      dist (actualC2HolderJet (actualC2HolderAffine f h t) j)
        (actualC2HolderJet (actualC2HolderAffine f h s) j)=
          ‖t-s‖*‖actualC2HolderJet h j‖ := by
    letI : NormedAddCommGroup (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (E →ᵇ E [×(j : ℕ)]→L[ℝ] F) :=
      BoundedContinuousFunction.instNormedAddCommGroup
    rw [dist_eq_norm,actualC2HolderAffine_jet_difference]
    exact norm_smul (t-s) (actualC2HolderJet h j)
  have hH : (nnHolderNorm a (fun x => iteratedFDeriv ℝ 2 (actualC2HolderAffine f h t).1 x-
      iteratedFDeriv ℝ 2 (actualC2HolderAffine f h s).1 x) : ℝ)=
      ‖t-s‖*(nnHolderNorm a (iteratedFDeriv ℝ 2 h.1) : ℝ) := by
    rw [he,h.2.2.2.nnHolderNorm_smul]
    simp only [NNReal.coe_mul,coe_nnnorm]
  change actualC2HolderDistance _ _=_
  dsimp only [actualC2HolderDistance]
  rw [hH]
  simp_rw [hJ]
  rw [←Finset.mul_sum,←mul_add]
  rfl

theorem actualC2HolderAffine_lipschitz {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) :
    LipschitzWith (Real.toNNReal (actualC2HolderNorm h)) (actualC2HolderAffine f h) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [actualC2HolderAffine_distance,Real.coe_toNNReal _ (actualC2HolderNorm_nonneg h),
    Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

theorem actualC2HolderAffine_tendsto_zero {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) :
    Tendsto (actualC2HolderAffine f h) (𝓝 0) (𝓝 f) := by
  have h0 : actualC2HolderAffine f h 0=f := by
    apply Subtype.ext
    change f.1+0 • h.1=f.1
    simp only [zero_smul,add_zero]
  have ht : Tendsto (actualC2HolderAffine f h) (𝓝 0)
      (𝓝 (actualC2HolderAffine f h 0)) :=
    (actualC2HolderAffine_lipschitz f h).continuous.continuousAt
  simpa only [h0] using ht

end WeightedCalderon.CriticalRegularity
