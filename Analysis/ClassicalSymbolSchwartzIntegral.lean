module
public import ActualUncutPhysicalDNClassicalSymbol
public import SchwartzActualPlaneInversion

/-! Actual classical order-one seminorms imply true ALL-Schwartz frequency
integrability of the local plane quantization. The bound is extracted from
the proved classical remainder at order zero. The literal 2*pi phase and
frequency rescaling are retained. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper FourierTransform
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem classicalOrderOneSymbol_zero_jet_bound
    {V Y : Set (X n)} {s : X n → X n → ℂ}
    (H : CompactClassicalAngularSymbol V Y 1 s) :
    ∃ C : ℝ,0<C ∧ ∀ y∈Y,∀ ξ,‖s y ξ‖≤C*(1+‖ξ‖) := by
  obtain ⟨C,hC,hBound⟩ := H.remainder 0 0 0
  refine ⟨C,hC,?_⟩
  intro y hy ξ
  simpa only [angularMixedJet,Finset.range_zero,Finset.sum_empty,smul_zero,
    sub_zero,norm_iteratedFDeriv_zero,Int.cast_one,Nat.cast_zero,Real.rpow_one]
      using hBound y hy ξ

theorem classicalOrderOneSymbol_rescaled_zero_jet_bound
    {V Y : Set (X n)} {s : X n → X n → ℂ}
    (H : CompactClassicalAngularSymbol V Y 1 s) (c : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ y∈Y,∀ ξ,‖s y (c • ξ)‖≤C*(1+‖ξ‖) := by
  obtain ⟨B,hB,hBound⟩ := classicalOrderOneSymbol_zero_jet_bound H
  refine ⟨B*(1+|c|),mul_pos hB (by positivity),?_⟩
  intro y hy ξ
  have h := hBound y hy (c • ξ)
  rw [norm_smul,Real.norm_eq_abs] at h
  apply h.trans
  have hAux : 1+|c| *‖ξ‖≤(1+|c|)*(1+‖ξ‖) := by
    nlinarith [abs_nonneg c,norm_nonneg ξ]
  exact (mul_le_mul_of_nonneg_left hAux hB.le).trans_eq (by ring)

theorem classicalOrderOneSymbol_schwartz_quantization_integrable
    {V Y : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (hYV : Y⊆V)
    (H : CompactClassicalAngularSymbol V Y 1 s)
    (f : 𝓢(X n,ℂ)) (y : X n) (hy : y∈Y) :
    Integrable (fun ξ : X n =>
      Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
        s y ((2*Real.pi) • ξ)*(𝓕 f) ξ) := by
  let g : 𝓢(X n,ℂ) := 𝓕 f
  obtain ⟨C,hC,hBound⟩ := classicalOrderOneSymbol_rescaled_zero_jet_bound H (2*Real.pi)
  have hs : ContDiff ℝ ∞ (fun ξ : X n => s y ((2*Real.pi) • ξ)) :=
    contDiffOn_univ.mp (H.smooth.comp
      (contDiff_const.prodMk ((contDiff_const (c := (2*Real.pi))).smul contDiff_id)).contDiffOn
        (fun ξ _ => ⟨hYV hy,mem_univ _⟩))
  have hPhase : Continuous (fun ξ : X n =>
      Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))) := by fun_prop
  have h0 : Integrable (fun ξ : X n => ‖g ξ‖) := g.integrable.norm
  have h1 : Integrable (fun ξ : X n => ‖ξ‖*‖g ξ‖) := by
    simpa only [_root_.pow_one] using g.integrable_pow_mul volume 1
  apply ((h0.add h1).const_mul C).mono'
    ((hPhase.mul hs.continuous).mul g.continuous).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => by
    change ‖Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
      s y ((2*Real.pi) • ξ)*g ξ‖≤C*(‖g ξ‖+‖ξ‖*‖g ξ‖)
    have hExp : ‖Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))‖=1 := by
      rw [Complex.norm_exp]
      simp
    rw [_root_.norm_mul,_root_.norm_mul,hExp,one_mul]
    exact (mul_le_mul_of_nonneg_right (hBound y hy ξ) (norm_nonneg (g ξ))).trans_eq (by ring))

end WeightedCalderon.GreenSource
