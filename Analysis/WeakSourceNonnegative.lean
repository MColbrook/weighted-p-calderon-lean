module

public import SmoothNegativeH10
public import LinearizedWeakForm

/-! Actual weak maximum principle for the uniformly noncritical DJ
Dirichlet source problem on a bounded open set. A constructed smooth
negative H10 test, its genuine chain rule, actual coefficient coercivity
and the literal all-H10 source equation imply nonnegative values.
No positivity of the inverse or Green kernel is assumed.
Reuse: PDEAtlas supported composition/coercivity, Apache-2.0.
The smooth negative-probe strategy also follows OpenAICalderon
GreenInversePositivity, commit 606ebcb3305a1780744151f8455e6ab81243e8fc,
Cârstea/Oksanen, BSD-3-Clause; the actual Sobolev/coercivity bridge is new.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

 theorem nonnegative_of_uniform_DJ_source {n : ℕ}
    (hn : 0 < n) (Ω : Set (Space n)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
    (F : DerivLp n 2 Ω) (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, 0 ≤ F x)
    (U : H¹₀(Ω))
    (hweak : ∀ W : H¹₀(Ω),
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
        wkpGradientCLM W.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω) =
        ∫ x, F x * wkpBaseCoordinateCLM W.val x ∂SobolevSpace.domainMeasure n Ω) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω, 0 ≤ wkpBaseCoordinateCLM U.val x := by
  let A := LinearizedLocal.coefficientLp Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hA := LinearizedLocal.coefficientLp_ae Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hEll := LinearizedLocal.coefficientLp_elliptic Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi hp
  obtain ⟨κ,hκ,hcoer⟩ := variableCoeffForm_isCoercive hn hΩb
    (multiplicationCoefficientOperator A) (integratedElliptic_multiplication_of_ae A hEll)
  obtain ⟨ψ,hψ,hzero,hnonpos,hneg,hslope,hcompose⟩ := exists_smooth_negative_H10_tests Ω hΩ.measurableSet
  obtain ⟨V,hbase,hgrad⟩ := hcompose U
  have hVV := LinearizedLocal.interior_form_eq_tensor p γ a A hA V.val V
  have hUV := LinearizedLocal.interior_form_eq_tensor p γ a A hA U.val V
  have hpoint : (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM V.val x),
      wkpGradientCLM V.val x⟫_ℝ) ≤ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
        wkpGradientCLM V.val x⟫_ℝ := by
    filter_upwards [hgrad,ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    let b := wkpGradientCLM U.val x
    let s := deriv ψ (wkpBaseCoordinateCLM U.val x)
    have hs : 0 ≤ s ∧ s ≤ 1 := hslope _
    have hpos : 0 ≤ ⟪fluxDerivative p (γ x) (a x) b,b⟫_ℝ := by
      by_cases hb : b = 0
      · simp [hb]
      · rw [real_inner_comm]
        exact (fluxDerivative_positive p (γ x) hp (lt_of_lt_of_le hc (hlo x hxΩ))
          (a x) b (norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hxΩ))) hb).le
    have hss : s * s ≤ s := by nlinarith [hs.1,hs.2]
    calc
      _ = (s*s) * ⟪fluxDerivative p (γ x) (a x) b,b⟫_ℝ := by
        rw [hx,map_smul,real_inner_smul_left,real_inner_smul_right]
        dsimp [s,b]
        ring
      _ ≤ s * ⟪fluxDerivative p (γ x) (a x) b,b⟫_ℝ := mul_le_mul_of_nonneg_right hss hpos
      _ = _ := by rw [hx,real_inner_smul_right]
  have hload : (∫ x, F x * wkpBaseCoordinateCLM V.val x ∂SobolevSpace.domainMeasure n Ω) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hF,hbase] with x hx hb
    rw [hb]
    exact mul_nonpos_of_nonneg_of_nonpos hx (hnonpos _)
  have hB : variableCoeffForm (multiplicationCoefficientOperator A) V V ≤ 0 := by
    have heq : variableCoeffForm (multiplicationCoefficientOperator A) V V =
        ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM V.val x),
          wkpGradientCLM V.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω := hVV.2
    rw [heq]
    exact (integral_mono_ae hVV.1 hUV.1 hpoint).trans ((hweak V).trans_le hload)
  have hVzero : V = 0 := by
    by_contra hV
    have hnV : 0 < ‖V‖ := norm_pos_iff.mpr hV
    have hpos := mul_pos (mul_pos hκ hnV) hnV
    exact (not_lt_of_ge ((hcoer V).trans hB)) hpos
  have hVbase : (wkpBaseCoordinateCLM V.val : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] fun _ => 0 := by
    rw [hVzero]
    exact Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n Ω)
  filter_upwards [hbase,hVbase] with x hx hz
  by_contra hbad
  have hlt : wkpBaseCoordinateCLM U.val x < 0 := lt_of_not_ge hbad
  have hψzero : ψ (wkpBaseCoordinateCLM U.val x) = 0 := hx.symm.trans hz
  exact (hneg _ hlt).ne hψzero

end WeightedCalderon.GreenSource
end
