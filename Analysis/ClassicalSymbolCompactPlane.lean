module
public import ClassicalSymbolSchwartzFubini
public import LinearPlaneFirstJets
public import PhysicalCanonicalSymbolRegularity

/-! Exact cancellation of the genuine physical DN plane phase, and actual
compact-output integrability for every individual covector. The complex
conormal contains BOTH real Poisson states. No response or integration
certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physicalCanonicalDNPlaneSymbol_phase_identity
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1))
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ψr ψi : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (ν y : X n) :
    Complex.exp (Complex.I*(⟪ν,y⟫_ℝ : ℂ))*
      physicalCanonicalDNPlaneSymbol D A E ψr ψi y ν=
        physicalPairSolutionConormal D A E ψr ψi (ν,y) := by
  unfold physicalCanonicalDNPlaneSymbol physicalPlaneDephase
  rw [planePhase_identity_eq_inner,div_one,←mul_assoc,
    mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]

theorem localized_classical_symbol_plane_integrable
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmV : tsupport m⊆V)
    (H : CompactClassicalAngularSymbol V (tsupport m) 1 s) (ν : X n) :
    Integrable (fun y : X n =>
      (m y:ℂ)*Complex.exp (Complex.I*(⟪ν,y⟫_ℝ : ℂ))*s y ν) := by
  let a := fun y : X n => (m y:ℂ)*Complex.exp (Complex.I*(⟪ν,y⟫_ℝ : ℂ))*s y ν
  have ha : ContDiff ℝ ∞ a := by
    apply CriticalRegularity.contDiff_order_of_contDiffOn_zero_off_closed
      (⊤ : ℕ∞) V (tsupport m) hV (isClosed_tsupport m) hmV a
    · exact ((Complex.ofRealCLM.contDiff.comp hm).mul
        ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
          ((contDiff_const (c := ν)).inner ℝ contDiff_id))).cexp).contDiffOn.mul
        (H.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun y hy => ⟨hy,mem_univ _⟩))
    · intro y hy
      simp only [a,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul]
  have has : tsupport a⊆tsupport m := by
    apply closure_minimal _ (isClosed_tsupport m)
    intro y hy
    by_contra h
    exact hy (by simp only [a,image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,zero_mul])
  have hac : HasCompactSupport a := hmc.of_isClosed_subset (isClosed_tsupport a) has
  exact ha.continuous.integrable_of_hasCompactSupport hac

theorem complexRealWeight_integral_real_pair
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : ℂ) (F : P → ℂ) (hF : Integrable F μ) :
    complexRealWeight c (∫ y,(F y).re ∂μ) (∫ y,(F y).im ∂μ)=
      (∫ y,F y*c ∂μ).re ∧
    complexRealWeight c (∫ y,(F y).im ∂μ) (-∫ y,(F y).re ∂μ)=
      (∫ y,F y*c ∂μ).im := by
  rw [integral_mul_const]
  have hr : (∫ y,(F y).re ∂μ)=(∫ y,F y ∂μ).re := integral_re hF
  have hi : (∫ y,(F y).im ∂μ)=(∫ y,F y ∂μ).im := integral_im hF
  rw [hr,hi]
  simp only [complexRealWeight,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  constructor <;> ring

end WeightedCalderon.GreenSource
