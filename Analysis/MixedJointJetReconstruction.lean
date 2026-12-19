module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Proof.CalderonN.ProductDerivativeWords
public import Proof.CalderonN.MixedSliceJets
public import Proof.CalderonN.LocalMixedParameterJetCalculus

/-! Full product jets from actual mixed jets, with the true standard norm.
The 2^k direction splitting and word sorting are adapted with attribution
from OpenAICalderon UniformProductInteriorJets/ProductDerivativeWords,
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause,
Copyright 2026 Catalin I. Carstea and Lauri Oksanen. Unequal arbitrary
real normed factors replace the previous equal Euclidean factors;
no harmonic or symbol certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem directionalWord_perm {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {u v : List (P × E)} (h : u.Perm v) :
    directionalWord u f = directionalWord v f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [directionalWord,ih]
  | swap a b l =>
    funext q
    have hF := contDiff_directionalWord hf l
    have hD := hF.fderiv_right (m := ∞) (by simp)
    simp only [directionalWord]
    rw [fderiv_clm_apply (hD.differentiable (by simp) q) (differentiableAt_const a),
      fderiv_clm_apply (hD.differentiable (by simp) q) (differentiableAt_const b)]
    simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply]
    exact (hF.contDiffAt (x := q)).isSymmSndFDerivAt (by simp) b a
  | trans _ _ hv hw => exact hv.trans hw

private theorem directionalWord_slice_left {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : List P) (y : E) :
    directionalWord w (fun x => f (x,y)) =
      fun x => directionalWord (w.map (fun v => (v,0))) f (x,y) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    funext x
    rw [List.map_cons,directionalWord,ih]
    have hF := contDiff_directionalWord hf (w.map (fun v => (v,(0:E))))
    have h := (((hF.differentiable (by simp) (x,y)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
    change (fderiv ℝ ((directionalWord (w.map (fun v => (v,0))) f) ∘ fun t => (t,y)) x) v = _
    rw [h]
    rfl

private theorem directionalWord_slice_right {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : List E) (x : P) :
    directionalWord w (fun y => f (x,y)) =
      fun y => directionalWord (w.map (fun v => (0,v))) f (x,y) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    funext y
    rw [List.map_cons,directionalWord,ih]
    have hF := contDiff_directionalWord hf (w.map (fun v => ((0:P),v)))
    have h := (((hF.differentiable (by simp) (x,y)).hasFDerivAt).comp y
      (hasFDerivAt_prodMk_right x y)).fderiv
    change (fderiv ℝ ((directionalWord (w.map (fun v => (0,v))) f) ∘ Prod.mk x) y) v = _
    rw [h]
    rfl

private def selectedComponent (v : Bool × (P × E)) : P × E :=
  if v.1 then (v.2.1,0) else (0,v.2.2)

private theorem exists_split_word (w : List (Bool × (P × E)))
    (hUnit : ∀ v ∈ w, ‖v.2‖ ≤ 1) :
    ∃ (l : List P) (r : List E), l.length+r.length = w.length ∧
      (∀ a ∈ l, ‖a‖ ≤ 1) ∧ (∀ b ∈ r, ‖b‖ ≤ 1) ∧
      (w.map selectedComponent).Perm
        (l.map (fun v => (v,0)) ++ r.map (fun v => (0,v))) := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp,by simp,List.Perm.nil⟩
  | cons v w ih =>
    obtain ⟨l,r,hLen,hl,hr,hPerm⟩ := ih (fun v hv => hUnit v (List.mem_cons_of_mem _ hv))
    have hv := hUnit v (List.mem_cons_self)
    rcases v with ⟨b,x,y⟩
    cases b
    · refine ⟨l,y::r,by simp only [List.length_cons]; omega,hl,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (norm_snd_le (x,z)).trans hv
        · exact hr z hz
      · simp only [List.map_cons,selectedComponent,Bool.false_eq_true,ite_false]
        exact (hPerm.cons (0,y)).trans List.perm_middle.symm
    · refine ⟨x::l,r,by simp only [List.length_cons]; omega,?_,hr,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (norm_fst_le (z,y)).trans hv
        · exact hl z hz
      · simpa only [List.map_cons,selectedComponent,ite_true,List.cons_append] using hPerm.cons (x,0)

private theorem opNorm_le_of_unit_product_dirs {k : ℕ}
    (L : (P × E) [×k]→L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin k → P × E, (∀ i, ‖v i‖ ≤ 1) → ‖L v‖ ≤ C) : ‖L‖ ≤ C := by
  apply L.opNorm_le_bound hC
  intro v
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [L.map_coord_zero i hi,norm_zero]
    positivity
  · push Not at hz
    let w (i : Fin k) := (‖v i‖)⁻¹ • v i
    have hnorm (i : Fin k) : ‖w i‖ = 1 := by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz i))]
    have he : v = fun i => ‖v i‖ • w i := by
      funext i
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hz i)) _).symm
    calc
      ‖L v‖ = ‖L (fun i => ‖v i‖ • w i)‖ := congrArg (fun z => ‖L z‖) he
      _ = (∏ i, ‖v i‖)*‖L w‖ := by
        rw [L.map_smul_univ,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg (v i)))]
      _ ≤ (∏ i, ‖v i‖)*C := mul_le_mul_of_nonneg_left (h w (fun i => (hnorm i).le))
        (Finset.prod_nonneg (fun i _ => norm_nonneg (v i)))
      _ = _ := mul_comm _ _

/-- Every full joint k-jet is bounded by 2^k times a common actual mixed-jet bound. -/
theorem norm_joint_jet_le_two_pow_mul_mixed
    (f : P × E → ℝ) (hf : ContDiff ℝ ∞ f) (p : P) (x : E)
    (k : ℕ) {M : ℝ} (hM : 0≤M)
    (hMixed : ∀ j≤k,∀ l≤k,
      ‖iteratedFDeriv ℝ j (fun s : P => iteratedFDeriv ℝ l (fun y => f (s,y)) x) p‖≤M) :
    ‖iteratedFDeriv ℝ k f (p,x)‖≤(2:ℝ)^k*M := by
  have hW (l : List P) (r : List E) (hl : l.length≤k) (hr : r.length≤k)
      (hLU : ∀ v∈l,‖v‖≤1) (hRU : ∀ v∈r,‖v‖≤1) :
      |directionalWord (l.map (fun v => (v,0))++r.map (fun v => (0,v))) f (p,x)|≤M := by
    let F := directionalWord (r.map (fun v => ((0:P),v))) f
    have hF := contDiff_directionalWord hf (r.map (fun v => ((0:P),v)))
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin r.length => E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin r.length => E) ℝ r.get
    let J := fun s : P => iteratedFDeriv ℝ r.length (fun y => f (s,y)) x
    have hJ : ContDiff ℝ ∞ J :=
      (contDiff_iteratedFDeriv_slice_right hf r.length).comp
        (contDiff_id.prodMk contDiff_const)
    have hL : ‖L‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro A
      change ‖A r.get‖≤1*‖A‖
      rw [one_mul]
      exact (A.le_opNorm r.get).trans (mul_le_of_le_one_right (norm_nonneg A)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun i _ => hRU _ (List.get_mem _ _))))
    have he : (fun s : P => F (s,x))=L ∘ J := by
      funext s
      have hS := congrFun (directionalWord_slice_right hf r s) x
      change directionalWord (r.map (fun v => ((0:P),v))) f (s,x)=_
      rw [←hS]
      change directionalWord r (fun y => f (s,y)) x=_
      conv_lhs => rw [←List.ofFn_get r]
      exact directionalWord_ofFn_eq_iteratedFDeriv
        (hf.comp (contDiff_const.prodMk contDiff_id)) _ _ _
    rw [directionalWord_append]
    change |directionalWord (l.map (fun v => (v,0))) F (p,x)|≤_
    rw [←congrFun (directionalWord_slice_left hF l x) p]
    have hFs : ContDiff ℝ ∞ (fun s : P => F (s,x)) :=
      hF.comp (contDiff_id.prodMk (contDiff_const (c := x)))
    have hDir := abs_directionalWord_le_iteratedFDeriv_of_unit hFs l p hLU
    refine hDir.trans ?_
    rw [he]
    exact ((L.norm_iteratedFDeriv_comp_left hJ.contDiffAt (by simp)).trans
      (mul_le_mul hL (hMixed l.length hl r.length hr) (norm_nonneg _) (by norm_num))).trans_eq
      (one_mul M)
  let q : P × E := (p,x)
  apply opNorm_le_of_unit_product_dirs _ (mul_nonneg (pow_nonneg (by norm_num) k) hM)
  intro v hv
  let L₀ := iteratedFDeriv ℝ k f q
  let sel (c : Bool) (i : Fin k) : P × E := selectedComponent (c,v i)
  have hsum (i : Fin k) : ∑ c : Bool, sel c i = v i := by
    rw [Fintype.sum_bool]
    simp [sel, selectedComponent, Prod.add_def]
  have hexpand : L₀ v = ∑ b : Fin k → Bool, L₀ (fun i => sel (b i) i) := by
    calc
      L₀ v = L₀ (fun i => ∑ c : Bool, sel c i) := congrArg L₀ (funext hsum).symm
      _ = _ := L₀.map_sum _
  have hterm (b : Fin k → Bool) : ‖L₀ (fun i => sel (b i) i)‖ ≤ M := by
    let w := List.ofFn (fun i => (b i,v i))
    have hw (z : Bool × (P × E)) (hz : z ∈ w) : ‖z.2‖ ≤ 1 := by
      rw [List.mem_ofFn] at hz
      obtain ⟨i,rfl⟩ := hz
      exact hv i
    obtain ⟨l,r,hLen,hl,hr,hPerm⟩ := exists_split_word w hw
    have hLen' : l.length+r.length = k := hLen.trans List.length_ofFn
    change ‖iteratedFDeriv ℝ k f q (fun i => sel (b i) i)‖ ≤ _
    rw [← directionalWord_ofFn_eq_iteratedFDeriv hf,Real.norm_eq_abs]
    have he : List.ofFn (fun i => sel (b i) i) = w.map selectedComponent := (List.map_ofFn (f := fun i : Fin k => (b i,v i)) (g := selectedComponent)).symm
    rw [he,directionalWord_perm hf hPerm]
    exact hW l r (by omega) (by omega) hl hr
  rw [show iteratedFDeriv ℝ k f q v = L₀ v from rfl,hexpand]
  calc
    _ ≤ ∑ b : Fin k → Bool, ‖L₀ (fun i => sel (b i) i)‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Fin k → Bool, M := Finset.sum_le_sum (fun b _ => hterm b)
    _ = (2 : ℝ)^k*(M) := by simp

end WeightedCalderon.DistributionRegularity
