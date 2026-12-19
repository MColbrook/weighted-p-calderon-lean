module
public import ClassicalAngularJetAddition
public import FrequencyScaledAngularJets

/-! Add the genuine smoothing correction with its ACTUAL physical
covector dilation, retaining EVERY homogeneous coefficient of an order-one
classical symbol. The remainder proof uses ordinary mixed Frechet jets
and all standard symbol weights. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set CalderonN CalderonPaper
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem classical_symbol_add_scaled_smoothing
    {U J : Set E} (hU : IsOpen U) (hJU : J ⊆ U)
    {s : E → E → ℂ} (H : CompactClassicalAngularSymbol U J 1 s)
    (a : E × E → ℂ) (ha : IsSmoothingSymbol a) (c : ℝ) (hc : c ≠ 0) :
    ∃ H' : CompactClassicalAngularSymbol U J 1
      (fun x ξ => s x ξ+a (x,c • ξ)),
      H'.coefficient=H.coefficient := by
  obtain ⟨hg,hRapid⟩ := rescaled_smoothing_symbol_angular_decay a ha c hc
  refine ⟨{
    smooth := H.smooth.add hg.contDiffOn
    cutoff := H.cutoff
    cutoffSmooth := H.cutoffSmooth
    cutoffZero := H.cutoffZero
    cutoffOne := H.cutoffOne
    coefficient := H.coefficient
    coefficientSmooth := H.coefficientSmooth
    homogeneous := H.homogeneous
    remainder := ?_
  },rfl⟩
  intro N j l
  obtain ⟨B,hB,hBound⟩ := H.remainder N j l
  obtain ⟨C,hC,hCorrection⟩ := hRapid j l (N+l)
  refine ⟨B+C,add_pos hB hC,?_⟩
  intro x hx ξ
  norm_num only [Int.cast_one]
  let R (q : E × E) := s q.1 q.2-
    H.cutoff q.2 • ∑ k ∈ Finset.range N, H.coefficient k q.1 q.2
  let g (q : E × E) := a (q.1,c • q.2)
  have hAdd := norm_angularMixedJet_add_local hU R g
    (classical_cutoff_remainder_smooth hU H N) hg j l x (hJU hx) ξ
  have hPower :
      ((1+‖ξ‖)^(N+l))⁻¹ ≤ (1+‖ξ‖)^((1:ℝ)-(N:ℝ)-(l:ℝ)) := by
    calc
      _ = (1+‖ξ‖)^(-((N+l : ℕ):ℝ)) := by
        rw [Real.rpow_neg,Real.rpow_natCast]
        positivity
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (norm_nonneg ξ)) (by push_cast; linarith)
  have hDec :
      ‖angularMixedJet j l (fun x ξ => a (x,c • ξ)) x ξ‖ ≤
        C*(1+‖ξ‖)^((1:ℝ)-(N:ℝ)-(l:ℝ)) := by
    have hDiv :
        ‖angularMixedJet j l (fun x ξ => a (x,c • ξ)) x ξ‖ ≤
          C/(1+‖ξ‖)^(N+l) :=
      (le_div_iff₀ (by positivity)).mpr (by
        simpa only [mul_comm] using hCorrection x ξ)
    exact hDiv.trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hPower hC.le)
  have he : (fun x ξ => s x ξ+a (x,c • ξ)-
      H.cutoff ξ • ∑ k ∈ Finset.range N, H.coefficient k x ξ) =
      (fun x ξ => R (x,ξ)+g (x,ξ)) := by
    funext x ξ
    dsimp only [R,g]
    ring
  change ‖angularMixedJet j l
    (fun x ξ => s x ξ+a (x,c • ξ)-
      H.cutoff ξ • ∑ k ∈ Finset.range N, H.coefficient k x ξ) x ξ‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖angularMixedJet j l (fun x ξ => R (x,ξ)) x ξ‖+
        ‖angularMixedJet j l (fun x ξ => g (x,ξ)) x ξ‖ := hAdd
    _ ≤ B*(1+‖ξ‖)^((1:ℝ)-(N:ℝ)-(l:ℝ))+
        C*(1+‖ξ‖)^((1:ℝ)-(N:ℝ)-(l:ℝ)) :=
      add_le_add (by simpa only [R,Int.cast_one] using hBound x hx ξ) hDec
    _ = _ := by ring

end WeightedCalderon.OscillatoryKernel
