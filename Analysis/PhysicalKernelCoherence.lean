module

public import PhysicalWindowJointKernel
public import PhysicalSourceCoherence

/-! Pointwise coherence of actual physical source-kernel rectangles.
All L2 sources are represented by the same genuine physical operator;
true zero-extension composition, overlap representative uniqueness and
L2 Riesz uniqueness imply exact pointwise overlap agreement.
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

 private theorem zeroExtension_pairing_left {n : ℕ}
    (Ω W : Set (Space n)) (hW : MeasurableSet W) (hWΩ : W ⊆ Ω)
    (F : DerivLp n 2 W) (g : Space n → ℝ) :
    (∫ y, g y * sourceExtension Ω W hW F y ∂SobolevSpace.domainMeasure n Ω) =
      ∫ y, g y * F y ∂SobolevSpace.domainMeasure n W := by
  simpa only [mul_comm] using sourceExtension_pairing Ω W hW hWΩ F g

variable {m : ℕ}

 theorem physical_inverse_kernels_agree
    (Ω : Set (Space (m+1))) (S : DerivLp (m+1) 2 Ω →L[ℝ] H¹(Ω))
    (U₁ U₂ V₁ V₂ : Set (Space (m+1)))
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hU₁Ω : U₁ ⊆ Ω) (hU₂Ω : U₂ ⊆ Ω) (hV₁Ω : V₁ ⊆ Ω) (hV₂Ω : V₂ ⊆ Ω)
    (K₁ K₂ : Space (m+1) × Space (m+1) → ℝ)
    (hK₁ : ContinuousOn K₁ (V₁ ×ˢ U₁)) (hK₂ : ContinuousOn K₂ (V₂ ×ˢ U₂))
    (hLp₁ : ∀ x ∈ V₁, MemLp (fun y => K₁ (x,y)) 2 (SobolevSpace.domainMeasure (m+1) U₁))
    (hLp₂ : ∀ x ∈ V₂, MemLp (fun y => K₂ (x,y)) 2 (SobolevSpace.domainMeasure (m+1) U₂))
    (hrep₁ : ∀ F : DerivLp (m+1) 2 U₁, ∃ f : Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f V₁ ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) V₁]
        (wkpBaseCoordinateCLM (restrictCLM hV₁.measurableSet hV₁Ω
          (S (sourceExtension Ω U₁ hU₁.measurableSet F))) : Space (m+1) → ℝ) ∧
      ∀ x ∈ V₁, Integrable (fun y => K₁ (x,y) * F y) (SobolevSpace.domainMeasure (m+1) U₁) ∧
        (∫ y, K₁ (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) U₁) = f x)
    (hrep₂ : ∀ F : DerivLp (m+1) 2 U₂, ∃ f : Space (m+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f V₂ ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) V₂]
        (wkpBaseCoordinateCLM (restrictCLM hV₂.measurableSet hV₂Ω
          (S (sourceExtension Ω U₂ hU₂.measurableSet F))) : Space (m+1) → ℝ) ∧
      ∀ x ∈ V₂, Integrable (fun y => K₂ (x,y) * F y) (SobolevSpace.domainMeasure (m+1) U₂) ∧
        (∫ y, K₂ (x,y) * F y ∂SobolevSpace.domainMeasure (m+1) U₂) = f x) :
    EqOn K₁ K₂ ((V₁ ∩ V₂) ×ˢ (U₁ ∩ U₂)) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  let W := U₁ ∩ U₂
  have hW : IsOpen W := hU₁.inter hU₂
  let G₁ : DerivLp (m+1) 2 W := restrictDerivLp (inter_subset_left : W ⊆ U₁)
    ((hLp₁ x hx.1).toLp (fun z => K₁ (x,z)))
  let G₂ : DerivLp (m+1) 2 W := restrictDerivLp (inter_subset_right : W ⊆ U₂)
    ((hLp₂ x hx.2).toLp (fun z => K₂ (x,z)))
  have hG₁ : (G₁ : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) W] fun z => K₁ (x,z) :=
    (restrictDerivLp_apply_ae (inter_subset_left : W ⊆ U₁) _).trans
      (ae_mono (domainMeasure_le inter_subset_left) (hLp₁ x hx.1).coeFn_toLp)
  have hG₂ : (G₂ : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) W] fun z => K₂ (x,z) :=
    (restrictDerivLp_apply_ae (inter_subset_right : W ⊆ U₂) _).trans
      (ae_mono (domainMeasure_le inter_subset_right) (hLp₂ x hx.2).coeFn_toLp)
  have hpair (F : DerivLp (m+1) 2 W) :
      (∫ z, G₁ z * F z ∂SobolevSpace.domainMeasure (m+1) W) =
        ∫ z, G₂ z * F z ∂SobolevSpace.domainMeasure (m+1) W := by
    obtain ⟨f₁,hf₁,hfr₁,hread₁⟩ := hrep₁ (sourceExtension U₁ W hW.measurableSet F)
    obtain ⟨f₂,hf₂,hfr₂,hread₂⟩ := hrep₂ (sourceExtension U₂ W hW.measurableSet F)
    have heq := physical_source_readings_agree Ω U₁ U₂ W V₁ V₂
      hU₁.measurableSet hU₂.measurableSet hW.measurableSet hV₁ hV₂ hU₁Ω hU₂Ω
      inter_subset_left inter_subset_right hV₁Ω hV₂Ω S F f₁ f₂
      hf₁.continuousOn hf₂.continuousOn hfr₁ hfr₂
    calc
      _ = ∫ z, K₁ (x,z) * F z ∂SobolevSpace.domainMeasure (m+1) W :=
        integral_congr_ae (hG₁.mono fun z hz => congrArg (fun t => t * F z) hz)
      _ = ∫ z, K₁ (x,z) * sourceExtension U₁ W hW.measurableSet F z
          ∂SobolevSpace.domainMeasure (m+1) U₁ :=
        (zeroExtension_pairing_left U₁ W hW.measurableSet inter_subset_left F (fun z => K₁ (x,z))).symm
      _ = f₁ x := (hread₁ x hx.1).2
      _ = f₂ x := heq hx
      _ = ∫ z, K₂ (x,z) * sourceExtension U₂ W hW.measurableSet F z
          ∂SobolevSpace.domainMeasure (m+1) U₂ := (hread₂ x hx.2).2.symm
      _ = ∫ z, K₂ (x,z) * F z ∂SobolevSpace.domainMeasure (m+1) W :=
        zeroExtension_pairing_left U₂ W hW.measurableSet inter_subset_right F (fun z => K₂ (x,z))
      _ = ∫ z, G₂ z * F z ∂SobolevSpace.domainMeasure (m+1) W :=
        (integral_congr_ae (hG₂.mono fun z hz => congrArg (fun t => t * F z) hz)).symm
  have hrow : G₁ = G₂ := riesz_row_unique W G₁ G₂ hpair
  have hcols : (fun z => K₁ (x,z)) =ᵐ[SobolevSpace.domainMeasure (m+1) W] fun z => K₂ (x,z) := by
    rw [hrow] at hG₁
    exact hG₁.symm.trans hG₂
  have hc₁ : ContinuousOn (fun z => K₁ (x,z)) W := hK₁.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hx.1,hz.1⟩)
  have hc₂ : ContinuousOn (fun z => K₂ (x,z)) W := hK₂.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hx.2,hz.2⟩)
  exact Measure.eqOn_open_of_ae_eq hcols hW hc₁ hc₂ hy

end WeightedCalderon.GreenSource
end
