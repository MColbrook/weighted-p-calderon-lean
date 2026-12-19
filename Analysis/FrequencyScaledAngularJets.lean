module
public import SmoothingMixedDecay

/-! Exact frequency dilation of genuine smoothing symbols in ordinary
angular jets, including every derivative and the standard 1+norm weight.
The inverse physical Fourier factor is a concrete application. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set CalderonN CalderonPaper
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem norm_angularMixedJet_frequency_scale_le
    (a : E × E → ℂ) (ha : ContDiff ℝ ∞ a) (c : ℝ)
    (j l : ℕ) (x ξ : E) :
    ‖angularMixedJet j l (fun x ξ => a (x,c • ξ)) x ξ‖ ≤
      ‖ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
        (fun _ : Fin l => c • ContinuousLinearMap.id ℝ E)‖ *
      ‖angularMixedJet j l (fun x ξ => a (x,ξ)) x (c • ξ)‖ := by
  let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  let T : (E [×l]→L[ℝ] ℂ) →L[ℝ] (E [×l]→L[ℝ] ℂ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
      (fun _ : Fin l => L)
  let F (x : E) := iteratedFDeriv ℝ l (fun ξ => a (x,ξ)) (c • ξ)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_iteratedFDeriv_slice_right ha l).comp
      (contDiff_id.prodMk contDiff_const)
  have he : (fun x : E => iteratedFDeriv ℝ l
      (fun ξ => a (x,c • ξ)) ξ) = T ∘ F := by
    funext x
    exact L.iteratedFDeriv_comp_right
      (ha.comp (contDiff_const.prodMk contDiff_id)) ξ (by simp)
  change ‖iteratedFDeriv ℝ j
    (fun x : E => iteratedFDeriv ℝ l (fun ξ => a (x,c • ξ)) ξ) x‖ ≤ _
  rw [he]
  exact T.norm_iteratedFDeriv_comp_left
    (show ContDiffAt ℝ (j : ℕ∞ω) F x from
      hF.contDiffAt.of_le (by simp)) le_rfl

theorem rescaled_smoothing_symbol_angular_decay
    (a : E × E → ℂ) (ha : IsSmoothingSymbol a)
    (c : ℝ) (hc : c ≠ 0) :
    ContDiff ℝ ∞ (fun q : E × E => a (q.1,c • q.2)) ∧
    ∀ j l N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : E),
      (1+‖ξ‖)^N *
        ‖angularMixedJet j l (fun x ξ => a (x,c • ξ)) x ξ‖ ≤ C := by
  refine ⟨ha.1.comp (contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)),?_⟩
  intro j l N
  obtain ⟨C,hC,hBound⟩ := smoothing_symbol_angular_mixed_decay a ha j l N
  let K : ℝ := 1+‖c⁻¹‖
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin l => c • ContinuousLinearMap.id ℝ E)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K^N*(1+‖T‖)*C,by positivity,?_⟩
  intro x ξ
  have hξ : ‖ξ‖ = ‖c⁻¹‖*‖c • ξ‖ := by
    rw [←norm_smul,inv_smul_smul₀ hc]
  have hw : (1+‖ξ‖)^N ≤ K^N*(1+‖c • ξ‖)^N := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [K]
    rw [hξ]
    nlinarith [norm_nonneg (c • ξ),norm_nonneg c⁻¹]
  have hJet := norm_angularMixedJet_frequency_scale_le a ha.1 c j l x ξ
  calc
    _ ≤ (1+‖ξ‖)^N*(‖T‖*
        ‖angularMixedJet j l (fun x ξ => a (x,ξ)) x (c • ξ)‖) :=
      mul_le_mul_of_nonneg_left hJet (by positivity)
    _ ≤ (K^N*(1+‖c • ξ‖)^N)*(‖T‖*
        ‖angularMixedJet j l (fun x ξ => a (x,ξ)) x (c • ξ)‖) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = K^N*‖T‖*((1+‖c • ξ‖)^N*
        ‖angularMixedJet j l (fun x ξ => a (x,ξ)) x (c • ξ)‖) := by ring
    _ ≤ K^N*‖T‖*C :=
      mul_le_mul_of_nonneg_left (hBound x (c • ξ)) (by positivity)
    _ ≤ K^N*(1+‖T‖)*C := by gcongr; linarith

end WeightedCalderon.OscillatoryKernel
