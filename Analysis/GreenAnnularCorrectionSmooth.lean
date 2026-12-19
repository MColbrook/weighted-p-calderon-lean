module

public import JointCutoffRemainder
public import SmoothCompactKernelIntegral

/-! Smoothness through the inner diagonal of the actual annular correction
integral, using only two genuinely separated kernel windows. The integral
is literal restricted Euclidean volume over one fixed compact transition
carrier. The parameter derivative is proved by the attributed compact
kernel integration theorem; no L2-valued source-family differentiability
or smooth correction certificate is an input. This calculus lemma does
not itself identify the correction with an inverse or compare Green kernels.
New proof: Codex AI. Dimension two is retained. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Set
open WeightedCalderon.WeakProblem

variable {n : ℕ}

 def greenCutoffCorrection (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (χ : Space n → ℝ) (G L : Space n × Space n → ℝ) (C : Set (Space n))
    (x y : Space n) : ℝ :=
  ∫ z in C, G (x,z) * linearizedCutoffRemainder p γ a χ (fun z => L (z,y)) z

 theorem greenCutoffCorrection_joint_contDiffOn
    (U X Y C : Set (Space n)) (hU : IsOpen U) (hX : IsOpen X) (hY : IsOpen Y)
    (hC : IsCompact C) (hCU : C ⊆ U)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U)
    (G L : Space n × Space n → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (X ×ˢ U))
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L (U ×ˢ Y)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × Space n => greenCutoffCorrection p γ a χ G L C z.1 z.2) (X ×ˢ Y) := by
  have hrem := linearizedCutoffRemainder_joint_contDiffOn U Y hU hY p γ a hγ ha hne χ hχ L hL
  have hGlift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × (Space n × Space n) => G (z.2.1,z.1)) (U ×ˢ (X ×ˢ Y)) :=
    hG.comp (contDiff_snd.fst.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2.1,hz.1⟩)
  have hRlift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Space n × (Space n × Space n) =>
        linearizedCutoffRemainder p γ a χ (fun x => L (x,z.2.2)) z.1) (U ×ˢ (X ×ˢ Y)) :=
    hrem.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2.2⟩)
  exact compact_volume_integral_contDiffOn C U (X ×ˢ Y) hC hCU hU (hX.prod hY)
    (fun z q => G (q.1,z) * linearizedCutoffRemainder p γ a χ (fun z => L (z,q.2)) z)
    (hGlift.mul hRlift)

 theorem cutoffRemainder_source_smooth_compact
    (Ω U : Set (Space n)) (Y : Set (Space n)) (hU : IsOpen U) (hY : IsOpen Y)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U) (hχc : HasCompactSupport χ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (htrans : tsupport χ \ B ⊆ U) (hUΩ : U ⊆ Ω)
    (L : Space n × Space n → ℝ) (hL : ContDiffOn ℝ (⊤ : ℕ∞) L (U ×ˢ Y))
    (y : Space n) (hy : y ∈ Y) :
    ContDiff ℝ (⊤ : ℕ∞) (linearizedCutoffRemainder p γ a χ (fun z => L (z,y))) ∧
    HasCompactSupport (linearizedCutoffRemainder p γ a χ (fun z => L (z,y))) ∧
    tsupport (linearizedCutoffRemainder p γ a χ (fun z => L (z,y))) ⊆ Ω := by
  have hlocal : ContDiffOn ℝ (⊤ : ℕ∞)
      (linearizedCutoffRemainder p γ a χ (fun z => L (z,y))) U :=
    (linearizedCutoffRemainder_joint_contDiffOn U Y hU hY p γ a hγ ha hne χ hχ L hL).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,hy⟩)
  have hsupport := linearizedCutoffRemainder_tsupport_subset p γ a χ (fun z => L (z,y)) B hB hχone
  have hzero (z : Space n) (hz : z ∉ tsupport χ \ B) :
      linearizedCutoffRemainder p γ a χ (fun z => L (z,y)) z = 0 :=
    cutoffRemainder_joint_zero_off_transition p γ a χ B hB hχone L (z,y) hz
  have hfull := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact U (tsupport χ \ B)
    hU (hχc.diff hB) htrans _ hlocal hzero
  exact ⟨hfull.1,hfull.2,hsupport.trans (htrans.trans hUΩ)⟩

end WeightedCalderon.GreenSource
end
