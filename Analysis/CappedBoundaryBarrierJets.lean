module

public import CappedBoundaryBarrierParameters
public import CappedFluxC11

/-!
# Actual relative capped-tensor contraction for a defining-function barrier

The true canonical tensor and flux are used in every estimate.  The
outside constants are min(1,p-1), max(1,p-1) and geometric jet budgets,
not the cap-dependent absolute ellipticity constants.  The final actual
jet barrier has a strictly negative constitutive-weight margin with k,A
chosen before every positive epsilon,L.  The subsequent differential
calculus must identify these jets with the actual smooth barrier; no PDE
comparison or boundary continuity conclusion is asserted here.
Author: Codex AI.  Reuse: the proved actual relative
tensor bound, canonical flux and rank-one identities, Mathlib finite-sum
inner-product and ordered-field proof tools.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def boundaryBarrierTrace (T H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,⟪EuclideanSpace.single i 1,T (H (EuclideanSpace.single i 1))⟫_ℝ

theorem boundaryBarrierTrace_add (T F G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    boundaryBarrierTrace T (F+G)=boundaryBarrierTrace T F+boundaryBarrierTrace T G := by
  simp only [boundaryBarrierTrace,add_apply,map_add,inner_add_right,Finset.sum_add_distrib]

theorem boundaryBarrierTrace_sub (T F G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    boundaryBarrierTrace T (F-G)=boundaryBarrierTrace T F-boundaryBarrierTrace T G := by
  simp only [boundaryBarrierTrace,sub_apply,map_sub,inner_sub_right,Finset.sum_sub_distrib]

theorem boundaryBarrierTrace_smul (T H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    boundaryBarrierTrace T (t • H)=t*boundaryBarrierTrace T H := by
  simp only [boundaryBarrierTrace,smul_apply,map_smul,real_inner_smul_right,Finset.mul_sum]

theorem boundaryBarrierTrace_rankOne (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n)) :
    boundaryBarrierTrace T (cappedRankOne r)=⟪r,T r⟫_ℝ := by
  simp only [boundaryBarrierTrace,cappedRankOne,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,map_smul,real_inner_smul_right,EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left,RCLike.conj_to_real,one_mul,mul_one]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]

theorem capped_barrier_trace_abs_le (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin n)) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    |boundaryBarrierTrace (cappedRegularizedTensor p 1 ε L a) H| ≤
      (n : ℝ)*cappedGradientBase ε L a ^ ((p-2)/2)*max 1 (p-1)*‖H‖ := by
  have hW : 0 ≤ cappedGradientBase ε L a ^ ((p-2)/2) :=
    (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) _).le
  have hM : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  unfold boundaryBarrierTrace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n,cappedGradientBase ε L a ^ ((p-2)/2)*max 1 (p-1)*‖H‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))‖=1 := by simp
      have hT := capped_tensor_apply_relative_norm_le p 1 ε L hp zero_le_one hε hL a
        (H (EuclideanSpace.single i 1))
      simp only [one_mul] at hT
      calc
        _ ≤ ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))‖*
            ‖cappedRegularizedTensor p 1 ε L a (H (EuclideanSpace.single i 1))‖ := abs_real_inner_le_norm _ _
        _ ≤ 1*(cappedGradientBase ε L a ^ ((p-2)/2)*max 1 (p-1)*‖H (EuclideanSpace.single i 1)‖) := by
          rw [hn]
          exact mul_le_mul_of_nonneg_left hT zero_le_one
        _ ≤ cappedGradientBase ε L a ^ ((p-2)/2)*max 1 (p-1)*‖H‖ := by
          rw [one_mul]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hM)
          simpa only [hn,mul_one] using H.le_opNorm (EuclideanSpace.single i 1)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem capped_barrier_drift_abs_le (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (a b : EuclideanSpace ℝ (Fin n)) :
    |⟪cappedRegularizedFlux p 1 ε L a,b⟫_ℝ| ≤
      cappedGradientBase ε L a ^ ((p-2)/2)*‖a‖*‖b‖ := by
  have hW := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL a) ((p-2)/2)
  simpa only [cappedRegularizedFlux,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hW,mul_assoc] using
    abs_real_inner_le_norm (cappedRegularizedFlux p 1 ε L a) b

def cappedBarrierJetOperator (p ε L : ℝ) (b a : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  boundaryBarrierTrace (cappedRegularizedTensor p 1 ε L a) H+
    ⟪cappedRegularizedFlux p 1 ε L a,b⟫_ℝ

theorem capped_barrier_jet_upper (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (c F G B D R k t : ℝ) (hc : 0 ≤ c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (a r b : EuclideanSpace ℝ (Fin n))
    (Hf Hρ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ha : ‖a‖ ≤ D) (hr : ‖r‖ ≤ R) (hfloor : c ≤ ‖r‖^2)
    (hb : ‖b‖ ≤ B) (hf : ‖Hf‖ ≤ F) (hρ : ‖Hρ‖ ≤ G) :
    cappedBarrierJetOperator p ε L b (a+t • r) (Hf+t • Hρ-(k*t) • cappedRankOne r) ≤
      cappedGradientBase ε L (a+t • r) ^ ((p-2)/2)*
        ((n : ℝ)*max 1 (p-1)*F+B*D+t*((n : ℝ)*max 1 (p-1)*G+B*R-k*min 1 (p-1)*c)) := by
  let q := a+t • r
  let W := cappedGradientBase ε L q ^ ((p-2)/2)
  let T := cappedRegularizedTensor p 1 ε L q
  have hW : 0 ≤ W := (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL q) _).le
  have hm : 0 ≤ min 1 (p-1) := le_min (by norm_num) (by linarith)
  have hM : 0 ≤ max 1 (p-1) := zero_le_one.trans (le_max_left _ _)
  have hq : ‖q‖ ≤ D+t*R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hr ht)
  have hTf : boundaryBarrierTrace T Hf ≤ W*((n : ℝ)*max 1 (p-1)*F) := by
    refine (le_abs_self _).trans ((capped_barrier_trace_abs_le p ε L hp hε hL q Hf).trans ?_)
    have hbnd := mul_le_mul_of_nonneg_left hf (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hW) hM)
    dsimp only [W]
    nlinarith only [hbnd]
  have hTρ : boundaryBarrierTrace T Hρ ≤ W*((n : ℝ)*max 1 (p-1)*G) := by
    refine (le_abs_self _).trans ((capped_barrier_trace_abs_le p ε L hp hε hL q Hρ).trans ?_)
    have hbnd := mul_le_mul_of_nonneg_left hρ (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hW) hM)
    dsimp only [W]
    nlinarith only [hbnd]
  have hTr : W*min 1 (p-1)*c ≤ ⟪r,T r⟫_ℝ := by
    have hl := (cappedRegularizedTensor_relative_bounds p 1 ε L zero_le_one hε hL q r).1
    simp only [one_mul] at hl
    exact (mul_le_mul_of_nonneg_left hfloor (mul_nonneg hW hm)).trans hl
  have hDrift : ⟪cappedRegularizedFlux p 1 ε L q,b⟫_ℝ ≤ W*((D+t*R)*B) := by
    refine (le_abs_self _).trans ((capped_barrier_drift_abs_le p ε L hε hL q b).trans ?_)
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hq hW) hb (norm_nonneg b)
      (mul_nonneg hW (by positivity))
    simpa only [mul_assoc] using hh
  unfold cappedBarrierJetOperator
  rw [boundaryBarrierTrace_sub,boundaryBarrierTrace_add,boundaryBarrierTrace_smul,
    boundaryBarrierTrace_smul,boundaryBarrierTrace_rankOne]
  change boundaryBarrierTrace T Hf+t*boundaryBarrierTrace T Hρ-(k*t)*⟪r,T r⟫_ℝ+
    ⟪cappedRegularizedFlux p 1 ε L q,b⟫_ℝ ≤ _
  calc
    _ ≤ W*((n : ℝ)*max 1 (p-1)*F)+t*(W*((n : ℝ)*max 1 (p-1)*G))-
        (k*t)*(W*min 1 (p-1)*c)+W*((D+t*R)*B) :=
      add_le_add (sub_le_sub (add_le_add hTf (mul_le_mul_of_nonneg_left hTρ ht))
        (mul_le_mul_of_nonneg_left hTr (mul_nonneg hk ht))) hDrift
    _=_ := by dsimp only [W,q];ring

theorem actual_capped_barrier_jet_margin
    (p c F G B D R d0 ρ : ℝ) (hp : 1 < p) (hc : 0 < c)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hρ : ρ ≤ d0)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (a r b : EuclideanSpace ℝ (Fin n))
    (Hf Hρ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ha : ‖a‖ ≤ D) (hr : ‖r‖ ≤ R) (hfloor : c ≤ ‖r‖^2)
    (hb : ‖b‖ ≤ B) (hf : ‖Hf‖ ≤ F) (hHρ : ‖Hρ‖ ≤ G) :
    let k := boundaryBarrierSlope n p c G B R
    let t := boundaryBarrierAmplitude n p c F G B D R d0*k*Real.exp (-k*ρ)
    cappedBarrierJetOperator p ε L b (a+t • r) (Hf+t • Hρ-(k*t) • cappedRankOne r) ≤
      -(cappedGradientBase ε L (a+t • r) ^ ((p-2)/2)) := by
  let k := boundaryBarrierSlope n p c G B R
  let t := boundaryBarrierAmplitude n p c F G B D R d0*k*Real.exp (-k*ρ)
  have hk : 0 < k := boundaryBarrierSlope_pos n p c G B R hp hc hG hB hR
  have ht : 0 ≤ t := by
    dsimp only [t]
    exact mul_nonneg (mul_nonneg (boundaryBarrierAmplitude_pos n p c F G B D R d0 hp hc hF hG hB hD hR).le hk.le)
      (Real.exp_pos _).le
  have hQ : boundaryBarrierDatumBudget n p F B D ≤ t :=
    boundaryBarrier_profile_slope_lower n p c F G B D R d0 ρ hp hc hF hG hB hD hR hρ
  have hco : (n : ℝ)*max 1 (p-1)*G+B*R-k*min 1 (p-1)*c ≤ -1 := by
    have hh := boundaryBarrierSlope_dominates n p c G B R hp hc
    change (n : ℝ)*max 1 (p-1)*G+B*R+1 ≤ k*min 1 (p-1)*c at hh
    linarith
  have hscalar : (n : ℝ)*max 1 (p-1)*F+B*D+
      t*((n : ℝ)*max 1 (p-1)*G+B*R-k*min 1 (p-1)*c) ≤ -1 := by
    have hh := mul_le_mul_of_nonneg_left hco ht
    unfold boundaryBarrierDatumBudget at hQ
    linarith
  have hW : 0 ≤ cappedGradientBase ε L (a+t • r) ^ ((p-2)/2) :=
    (Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hL (a+t • r)) _).le
  exact (capped_barrier_jet_upper p ε L hp hε hL c F G B D R k t hc.le hF hG hB hD hR hk.le ht
    a r b Hf Hρ ha hr hfloor hb hf hHρ).trans
      ((mul_le_mul_of_nonneg_left hscalar hW).trans_eq (by ring))
end WeightedCalderon.CriticalRegularity
