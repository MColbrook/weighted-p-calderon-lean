module
public import ClassicalSymbolSchwartzIntegral
public import SupportedFiniteRegularity
public import Mathlib.MeasureTheory.Integral.Prod

/-! Genuine frequency/space Fubini for an actual classical order-one symbol.
The compact output density is an arbitrary true smooth function; the physical
application substitutes the ACTUAL surface Jacobian times the output test.
All integrability is derived from the classical remainder estimate and the
Schwartz moments. The literal Fourier 2*pi convention is retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper FourierTransform
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def physicalSymbolQuantization (s : X n → X n → ℂ)
    (f : 𝓢(X n,ℂ)) (y : X n) : ℂ :=
  ∫ ξ : X n,Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
    s y ((2*Real.pi) • ξ)*(𝓕 f) ξ

theorem localized_classical_symbol_schwartz_joint_integrable
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmV : tsupport m⊆V)
    (H : CompactClassicalAngularSymbol V (tsupport m) 1 s)
    (f : 𝓢(X n,ℂ)) :
    Integrable (fun q : X n × X n =>
      (m q.1:ℂ)*Complex.exp (Complex.I*(⟪q.2,(2*Real.pi) • q.1⟫_ℝ : ℂ))*
        s q.1 ((2*Real.pi) • q.2)*(𝓕 f) q.2)
      ((volume : Measure (X n)).prod volume) := by
  let g : 𝓢(X n,ℂ) := 𝓕 f
  let a : X n × X n → ℂ := fun q => (m q.1:ℂ)*s q.1 ((2*Real.pi) • q.2)
  have ha : ContDiff ℝ ∞ a := by
    apply CriticalRegularity.contDiff_order_of_contDiffOn_zero_off_closed
      (⊤ : ℕ∞) (V ×ˢ (univ : Set (X n)))
      (tsupport m ×ˢ (univ : Set (X n))) (hV.prod isOpen_univ)
      ((isClosed_tsupport m).prod isClosed_univ) (prod_mono hmV Subset.rfl) a
    · exact (Complex.ofRealCLM.contDiff.comp (hm.comp contDiff_fst)).contDiffOn.mul
        (H.smooth.comp
          (contDiff_fst.prodMk
            ((contDiff_const (c := (2*Real.pi))).smul contDiff_snd)).contDiffOn
          (fun q hq => ⟨hq.1,mem_univ _⟩))
    · intro q hq
      have hqm : q.1∉tsupport m := fun h => hq ⟨h,mem_univ _⟩
      simp only [a,image_eq_zero_of_notMem_tsupport hqm,Complex.ofReal_zero,zero_mul]
  have hPhase : Continuous (fun q : X n × X n =>
      Complex.exp (Complex.I*(⟪q.2,(2*Real.pi) • q.1⟫_ℝ : ℂ))) := by fun_prop
  have hMeas : AEStronglyMeasurable (fun q : X n × X n =>
      (m q.1:ℂ)*Complex.exp (Complex.I*(⟪q.2,(2*Real.pi) • q.1⟫_ℝ : ℂ))*
        s q.1 ((2*Real.pi) • q.2)*g q.2)
      ((volume : Measure (X n)).prod volume) := by
    have hc := (hPhase.mul ha.continuous).mul (g.continuous.comp continuous_snd)
    have h := hc.aestronglyMeasurable (μ := (volume : Measure (X n)).prod volume)
    convert h using 1
    funext q
    dsimp only [a,Pi.mul_apply,Function.comp_apply]
    ring
  obtain ⟨C,hC,hBound⟩ := classicalOrderOneSymbol_rescaled_zero_jet_bound H (2*Real.pi)
  have h0 : Integrable (fun ξ : X n => ‖g ξ‖) := g.integrable.norm
  have h1 : Integrable (fun ξ : X n => ‖ξ‖*‖g ξ‖) := by
    simpa only [_root_.pow_one] using g.integrable_pow_mul volume 1
  have hmI : Integrable m := hm.continuous.integrable_of_hasCompactSupport hmc
  apply (hmI.norm.mul_prod ((h0.add h1).const_mul C)).mono' hMeas
  exact Filter.Eventually.of_forall (fun q => by
    change ‖(m q.1:ℂ)*Complex.exp (Complex.I*(⟪q.2,(2*Real.pi) • q.1⟫_ℝ : ℂ))*
      s q.1 ((2*Real.pi) • q.2)*g q.2‖≤‖m q.1‖*(C*(‖g q.2‖+‖q.2‖*‖g q.2‖))
    by_cases hy : q.1∈tsupport m
    · have hExp : ‖Complex.exp (Complex.I*(⟪q.2,(2*Real.pi) • q.1⟫_ℝ : ℂ))‖=1 := by
        rw [Complex.norm_exp];simp
      rw [_root_.norm_mul,_root_.norm_mul,_root_.norm_mul,hExp,mul_one,Complex.norm_real]
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hBound q.1 hy q.2) (norm_nonneg (g q.2)))
        (norm_nonneg (m q.1))).trans_eq
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul,
        norm_zero,le_refl])

theorem localized_classical_symbol_schwartz_Fubini
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmV : tsupport m⊆V)
    (H : CompactClassicalAngularSymbol V (tsupport m) 1 s)
    (f : 𝓢(X n,ℂ)) :
    (∫ ξ : X n,∫ y : X n,
      (m y:ℂ)*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
        s y ((2*Real.pi) • ξ)*(𝓕 f) ξ)=
      ∫ y : X n,(m y:ℂ)*physicalSymbolQuantization s f y := by
  have hI := localized_classical_symbol_schwartz_joint_integrable hV m hm hmc hmV H f
  calc
    _ = ∫ y : X n,∫ ξ : X n,
        (m y:ℂ)*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
          s y ((2*Real.pi) • ξ)*(𝓕 f) ξ :=
      (integral_integral_swap hI).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        simp only [physicalSymbolQuantization,←integral_const_mul,mul_assoc])

end WeightedCalderon.GreenSource
