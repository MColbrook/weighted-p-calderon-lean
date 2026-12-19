module
public import ActualScaledSobolevEmbedding
/-! A SAME genuine C2 representative has the sharp semiclassical value
and first-derivative bounds, with h^(-n/2), for EVERY h>0. The
representative is chosen BEFORE h. Actual weak/classical derivative
uniqueness supplies the rows; continuous full-support reading makes
the estimate pointwise. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Semiclassical
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_sharp_scaled_C2_representatives
    {n k : ℕ} [NeZero n] (hk : (n:ℝ)<2*(k:ℝ))
    (hm : 3+n/2 ≤ k+1) :
    ∃ C : ℝ,0<C ∧ ∀ U : WkpSpaceOn n (k+1) 2 univ,
      ∃ f : (ℝ^n)→ℝ,ContDiff ℝ 2 f ∧ f=ᵐ[volume] baseRepresentative U ∧
        ∀ h : ℝ,0<h → ∀ x : ℝ^n,
          |f x| ≤ C*h^(-(n:ℝ)/2)*scaledHilbertNorm h U ∧
          ∀ i : Fin n,h*|PDE.partialDeriv i f x| ≤
            C*h^(-(n:ℝ)/2)*scaledHilbertNorm h U := by
  have hOrder : (n:ℝ)/2+(1:ℝ)<((k+1:ℕ):ℝ) := by
    push_cast
    linarith
  obtain ⟨C,hC,hRows⟩ := exists_actual_whole_scaled_derivative_embedding
    (n:=n) (m:=k+1) (j:=1) (by simpa only [Nat.cast_one] using hOrder)
  obtain ⟨_A,_hA,hRepresentatives⟩ :=
    exists_uniform_C2_sobolev_representatives hk hm
  refine ⟨C,hC,?_⟩
  intro U
  obtain ⟨f,hf,hRep,_hFirst,_hBound⟩ := hRepresentatives U
  refine ⟨f,hf,hRep,?_⟩
  intro h hh
  let B := C*h^(-(n:ℝ)/2)*scaledHilbertNorm h U
  have hBase : ∀ x,‖f x‖ ≤ B := by
    apply continuous_norm_le_of_ae f hf.continuous B
    filter_upwards [hRep,hRows h hh U (baseIndex n (k+1)) (by simp)] with x hx hb
    rw [Real.norm_eq_abs,hx]
    change |wkpCoordinateCLM (baseIndex n (k+1)) U x| ≤ B
    simpa only [baseIndex_toList,List.length_nil,pow_zero,one_mul] using hb
  have hDeriv (i : Fin n) : ∀ x,h*|PDE.partialDeriv i f x| ≤ B := by
    let alpha : DerivIndex n (k+1) := derivIndexOfList [i] (by simp)
    have hLen : alpha.toList.length=1 := by
      rw [DerivIndex.toList_length]
      rfl
    have hd : PDE.partialDeriv i f=ᵐ[volume]
        (fun x => wkpCoordinateCLM alpha U x) := by
      simpa only [PDE.iteratedPartialDeriv,wkpCoordinateCLM_apply] using
        classicalDerivativeWord_ae U f hf hRep [i] (by simp) (by simp)
    have hc : Continuous (fun x => h*PDE.partialDeriv i f x) :=
      continuous_const.mul
        (((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).continuous)
    have hb : ∀ x,‖h*PDE.partialDeriv i f x‖ ≤ B := by
      apply continuous_norm_le_of_ae _ hc B
      filter_upwards [hd,hRows h hh U alpha (by rw [hLen])] with x hx hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos hh,hx]
      simpa only [hLen,pow_one] using hy
    intro x
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos hh] using hb x
  intro x
  exact ⟨by simpa only [Real.norm_eq_abs] using hBase x,fun i => hDeriv i x⟩

end WeightedCalderon.Nonlinear
end
