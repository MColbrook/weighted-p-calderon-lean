module
public import SobolevClassicalRepresentative
public import SemiclassicalHilbert
/-! Literal sharp h*partial embedding on the actual whole Sobolev graph.
Every scaled weak row is controlled with the precise h^(-n/2) loss,
for EVERY integer m>n/2+j. No pointwise bound or extension certificate
is an input. This is the whole-space analytic step of D030; genuine
smooth-domain extension remains a separate subsequent construction.
Codex AI; pinned PDEAtlas/Mathlib native
Sobolev embedding and exact dilation are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Semiclassical
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_dilation_coordinate_ae {n m : ℕ}
    (h : ℝ) (hh : 0<h) (U : W^{m,2}(ℝ^n)) (α : DerivIndex n m) :
    (wkpCoordinateCLM α (dilationWkpCLM (by norm_num) h hh.ne' U) : ℝ^n→ℝ)
      =ᵐ[volume] fun x => h^α.toList.length*wkpCoordinateCLM α U (h • x) := by
  have hd :
      (wkpCoordinateCLM α (dilationWkpCLM (by norm_num) h hh.ne' U) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n univ]
          fun x => h^α.toList.length*wkpCoordinateCLM α U (h • x) := by
    rw [dilationWkpCLM_coordinate]
    have hs := Lp.coeFn_smul (h^α.toList.length)
      (Lp.compSMul (domainMeasure n univ) (2:ENNReal) h hh.ne' (wkpCoordinateCLM α U))
    have hc := Lp.coeFn_compSMul (domainMeasure n univ) (2:ENNReal) h hh.ne'
      (wkpCoordinateCLM α U)
    filter_upwards [hs,hc] with x hx hy
    simpa only [Pi.smul_apply,smul_eq_mul,hy] using hx
  simpa only [domainMeasure,Measure.restrict_univ] using hd

theorem exists_actual_whole_scaled_derivative_embedding
    {n m j : ℕ} [NeZero n] (hOrder : (n:ℝ)/2+(j:ℝ)< m) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h → ∀ U : W^{m,2}(ℝ^n),
      ∀ α : DerivIndex n m,α.toList.length≤j →
        ∀ᵐ x ∂volume,
          h^α.toList.length*|wkpCoordinateCLM α U x|≤
            C*h^(-(n:ℝ)/2)*scaledHilbertNorm h U := by
  have hjm : j≤ m := by
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    have hj : (j:ℝ)< m := by linarith
    exact_mod_cast hj.le
  have hRest : (n:ℝ)<2*((m-j:ℕ):ℝ) := by
    rw [Nat.cast_sub hjm]
    linarith
  obtain ⟨C,hC,hBound⟩ :=
    WeightedCalderon.Nonlinear.exists_wholeHk_ae_bound (n:=n) (k:=m-j) hRest
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC,?_⟩
  intro h hh U α hα
  let V : W^{m,2}(ℝ^n) := dilationWkpCLM (by norm_num) h hh.ne' U
  have hWord : α.toList.length+(m-j)≤ m := by omega
  let W : W^{m-j,2}(ℝ^n) := derivativeWordCLM α.toList hWord V
  have hW : baseRepresentative W=(wkpCoordinateCLM α V : ℝ^n→ℝ) := by
    dsimp only [W]
    rw [baseRepresentative_derivativeWordCLM]
    simp only [derivIndexOfList_toList,wkpCoordinateCLM_apply]
  have hb : ∀ᵐ x ∂volume,|wkpCoordinateCLM α V x|≤C*‖V‖ := by
    filter_upwards [hBound W] with x hx
    rw [hW] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      (norm_derivativeWordCLM_apply_le α.toList hWord V) (zero_le_one.trans hC))
  have hScaled : ∀ᵐ x ∂volume,
      h^α.toList.length*|wkpCoordinateCLM α U (h • x)|≤C*‖V‖ := by
    filter_upwards [hb,actual_dilation_coordinate_ae h hh U α] with x hx hd
    rw [hd,abs_mul,abs_of_nonneg (pow_nonneg hh.le _)] at hx
    exact hx
  have hBack : ∀ᵐ x ∂volume,
      h^α.toList.length*|wkpCoordinateCLM α U x|≤C*‖V‖ := by
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (ℝ^n)) (inv_ne_zero hh.ne')
    filter_upwards [hq.ae hScaled] with x hx
    simpa only [smul_smul,mul_inv_cancel₀ hh.ne',one_smul] using hx
  have hNorm : ‖V‖=h^(-(n:ℝ)/2)*scaledHilbertNorm h U := by
    dsimp only [V]
    rw [norm_dilation_eq_scaledHilbertNorm hh U,dilationL2Factor_eq hh]
  filter_upwards [hBack] with x hx
  exact hx.trans_eq (by rw [hNorm]; ring)

end WeightedCalderon.Semiclassical
end
