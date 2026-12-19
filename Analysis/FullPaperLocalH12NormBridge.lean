module
public import FullPaperFractionalBoundarySourceBridge
/-! True full Gagliardo graph norm control by the displayed pure H^(1/2)
norm. No regularity or norm bound for the represented function is assumed.
Codex AI; native graph-norm and actual difference-quotient
identities are the attributed PDEAtlas fractional space proofs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open SobolevSpace MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem native_localH12_norm_le {m : ℕ}
    (u : Fractional.GagliardoSpace m (1-1/(2 : ℝ)) univ
      (p := ENNReal.ofReal (2 : ℝ)))
    (f : Space m → ℝ)
    (hRep : (Fractional.GagliardoSpace.toLp m (1-1/(2 : ℝ)) univ u : Space m → ℝ)
      =ᵐ[volume] f) :
    ‖u‖ ≤ localH12Norm f := by
  have h22 : ENNReal.ofReal (2 : ℝ)=(2 : ENNReal) := by norm_num
  have hRep0 : (Fractional.GagliardoSpace.toLp m (1-1/(2 : ℝ)) univ u : Space m → ℝ)
      =ᵐ[volume.restrict (univ : Set (Space m))] f := by
    simpa only [Measure.restrict_univ] using hRep
  have hDiffFun :
      Fractional.diffQuot m (1-1/(2 : ℝ)) f (p := ENNReal.ofReal (2 : ℝ)) =
        localH12Difference f := by
    funext z
    simp only [Fractional.diffQuot,localH12Difference,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),smul_eq_mul]
  have hDiff0 :
      (Fractional.GagliardoSpace.differenceQuotient m (1-1/(2 : ℝ)) univ u :
        Space m × Space m → ℝ) =ᵐ[Fractional.gagliardoProductMeasure m univ]
          localH12Difference f :=
    ((Fractional.GagliardoSpace.differenceQuotient_apply_ae u).trans
      (Fractional.diffQuot_congr_ae hRep0)).trans
        (.of_forall (congrFun hDiffFun))
  have hValueNorm : ‖Fractional.GagliardoSpace.toLp m (1-1/(2 : ℝ)) univ u‖ =
      (eLpNorm f 2 (volume : Measure (Space m))).toReal := by
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    calc
      _ = eLpNorm f (ENNReal.ofReal (2 : ℝ))
          (volume.restrict (univ : Set (Space m))) := eLpNorm_congr_ae hRep0
      _ = _ := by simp only [h22,Measure.restrict_univ]
  have hDifferenceNorm :
      ‖Fractional.GagliardoSpace.differenceQuotient m (1-1/(2 : ℝ)) univ u‖ =
        (eLpNorm (localH12Difference f) 2
          ((volume : Measure (Space m)).prod volume)).toReal := by
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    calc
      _ = eLpNorm (localH12Difference f) (ENNReal.ofReal (2 : ℝ))
          (Fractional.gagliardoProductMeasure m univ) := eLpNorm_congr_ae hDiff0
      _ = _ := by simp only [h22,Fractional.gagliardoProductMeasure,Measure.restrict_univ]
  have hSq : ‖u‖ ^ 2 =
      ‖Fractional.GagliardoSpace.toLp m (1-1/(2 : ℝ)) univ u‖ ^ 2 +
      ‖Fractional.GagliardoSpace.differenceQuotient m (1-1/(2 : ℝ)) univ u‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_ofNat] using
      (Fractional.GagliardoSpace.norm_rpow_eq (p := ENNReal.ofReal (2 : ℝ))
        ENNReal.ofReal_ne_top u)
  have hValue0 : 0 ≤ (eLpNorm f 2 (volume : Measure (Space m))).toReal :=
    ENNReal.toReal_nonneg
  have hDifference0 : 0 ≤ (eLpNorm (localH12Difference f) 2
      ((volume : Measure (Space m)).prod volume)).toReal := ENNReal.toReal_nonneg
  unfold localH12Norm
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hValue0 hDifference0)).mp
  rw [hSq,hValueNorm,hDifferenceNorm]
  nlinarith [mul_nonneg hValue0 hDifference0]

end PalomarPaper
end
