module
public import LocalizedClassicalSymbolJets
public import LinearPlaneAllJets
public import Proof.CalderonN.BilinearFamilyJetBounds

/-! ALL actual output derivatives of the localized oscillatory symbol have
genuine finite polynomial frequency growth. This is the derivative majorant
for actual Schwartz quantization, not an operator regularity certificate.
Codex AI; attributed pinned bilinear and plane-wave calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem localizedClassicalSymbol_plane_output_finite_jets
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmV : tsupport m⊆V)
    (H : CompactClassicalAngularSymbol V (tsupport m) 1 s) (N : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ (ν y : X n),∀ j≤N,
      ‖iteratedFDeriv ℝ j (fun x : X n =>
        Complex.exp (Complex.I*(⟪ν,x⟫_ℝ : ℂ))*localizedClassicalSymbol m s (x,ν)) y‖
          ≤B*(1+‖ν‖)^(N+1) := by
  obtain ⟨C,hC,hA⟩ := localizedClassicalSymbol_output_finite_jets hV m hm hmc hmV H N
  obtain ⟨D,hD,hPlane⟩ := linearPlaneWave_finite_jet_bound (E := X n) N
  let L := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨‖L‖*2^N*D*C,by positivity,?_⟩
  intro ν y j hj
  have hExp : ContDiff ℝ ∞ (fun x : X n => Complex.exp (Complex.I*(⟪ν,x⟫_ℝ : ℂ))) :=
    ((contDiff_const (c := Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp (innerSL ℝ ν).contDiff)).cexp
  have hAS : ContDiff ℝ ∞ (fun x : X n => localizedClassicalSymbol m s (x,ν)) :=
    (localizedClassicalSymbol_smooth hV m hm hmV H.smooth).comp
      (contDiff_id.prodMk contDiff_const)
  have hMul := ShrinkingSpheres.norm_iteratedFDeriv_bilinear_common_bound L
    (fun x : X n => Complex.exp (Complex.I*(⟪ν,x⟫_ℝ : ℂ)))
    (fun x : X n => localizedClassicalSymbol m s (x,ν)) y hExp.contDiffAt hAS.contDiffAt
    N (D*(1+‖ν‖)^N) (C*(1+‖ν‖)) (by positivity) (by positivity)
      (hPlane ν y) (fun k hk => hA y ν k hk) j hj
  exact hMul.trans_eq (by rw [pow_succ];ring)

end WeightedCalderon.GreenSource
