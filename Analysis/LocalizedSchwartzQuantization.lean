module
public import DominatedParameterSmoothIntegral
public import LocalizedClassicalPlaneJets
public import SchwartzPolynomialWeight

/-! The actual localized classical symbol quantization sends EVERY Schwartz
input to a genuinely globally smooth output. All Frechet derivative
majorants are DERIVED from the actual classical seminorms and true plane
jets; pinned dominated differentiation proves the conclusion.
Codex AI; no smooth-output certificate premise. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper
open WeightedCalderon.CompactParameterIntegral
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem localized_physicalSymbolQuantization_smooth
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmV : tsupport m⊆V)
    (H : CompactClassicalAngularSymbol V (tsupport m) 1 s)
    (f : 𝓢(X n,ℂ)) :
    ContDiff ℝ ∞ (fun y : X n => (m y:ℂ)*physicalSymbolQuantization s f y) := by
  let c : ℝ := 2*Real.pi
  let g : 𝓢(X n,ℂ) := 𝓕 f
  let F := fun (y ξ : X n) =>
    Complex.exp (Complex.I*(⟪c • ξ,y⟫_ℝ : ℂ))*
      localizedClassicalSymbol m s (y,c • ξ)*g ξ
  have hAS := localizedClassicalSymbol_smooth hV m hm hmV H.smooth
  have hExp : ContDiff ℝ ∞ (fun q : X n × X n =>
      Complex.exp (Complex.I*(⟪c • q.2,q.1⟫_ℝ : ℂ))) :=
    ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_const (c := c)).smul contDiff_snd).inner ℝ contDiff_fst))).cexp
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    (hExp.mul (hAS.comp (contDiff_fst.prodMk
      ((contDiff_const (c := c)).smul contDiff_snd)))).mul (g.smooth'.comp contDiff_snd)
  have hJets : DominatedParameterJets F volume := by
    intro k
    obtain ⟨C,hC,hBound⟩ := localizedClassicalSymbol_plane_output_finite_jets hV m hm hmc hmV H k
    let D : ℝ := 1+|c|
    have hD : 0≤D := by dsimp only [D];positivity
    have hPoly := integrable_schwartz_one_add_norm_pow g (k+1)
    refine ⟨fun ξ => (C*D^(k+1))*((1+‖ξ‖)^(k+1)*‖g ξ‖),
      hPoly.const_mul (C*D^(k+1)),?_⟩
    intro y ξ
    let P := fun z : X n => Complex.exp (Complex.I*(⟪c • ξ,z⟫_ℝ : ℂ))*
      localizedClassicalSymbol m s (z,c • ξ)
    have hP : ContDiff ℝ ∞ P :=
      (hExp.comp (contDiff_id.prodMk contDiff_const)).mul
        (hAS.comp (contDiff_id.prodMk contDiff_const))
    have he : (fun z : X n => F z ξ)=(fun z : X n => g ξ • P z) := by
      funext z
      dsimp only [F,P,smul_eq_mul]
      ring
    have hscale : 1+‖c • ξ‖≤D*(1+‖ξ‖) := by
      rw [norm_smul,Real.norm_eq_abs]
      dsimp only [D]
      nlinarith [abs_nonneg c,norm_nonneg ξ]
    rw [he,iteratedFDeriv_const_smul_apply' (hP.contDiffAt.of_le (by simp)),norm_smul]
    calc
      _ ≤ ‖g ξ‖*(C*(1+‖c • ξ‖)^(k+1)) :=
        mul_le_mul_of_nonneg_left (hBound (c • ξ) y k le_rfl) (norm_nonneg _)
      _ ≤ ‖g ξ‖*(C*(D*(1+‖ξ‖))^(k+1)) := by
        gcongr
      _ = _ := by rw [mul_pow];ring
  have hInt : ContDiff ℝ ∞ (fun y : X n => ∫ ξ : X n,F y ξ) :=
    contDiff_dominated_parameter_integral F hF volume hJets
  have he (y : X n) :
      (∫ ξ : X n,F y ξ)=(m y:ℂ)*physicalSymbolQuantization s f y := by
    rw [physicalSymbolQuantization,←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun ξ => by
      dsimp only [F,localizedClassicalSymbol,g,c]
      simp only [inner_smul_left,inner_smul_right,conj_trivial]
      ring)
  convert hInt using 1
  funext y
  exact (he y).symm

end WeightedCalderon.GreenSource
