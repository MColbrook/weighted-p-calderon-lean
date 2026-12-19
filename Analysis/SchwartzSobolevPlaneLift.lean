module
public import SchwartzClosedPlaneLift

/-! Actual Schwartz reconstruction in the genuine native H1 graph, followed
by EVERY bounded real weak readout. Compact plane lifts are constructed from
actual jets; Fourier inversion is proved before the bounded Sobolev map is
applied. No point evaluation on an L2 quotient or response certificate occurs.
Codex AI; attributed closed-jet/Sobolev proofs and
Mathlib Fourier inversion / Bochner continuous-linear-map calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonN.BallDirichlet FourierTransform
open WeightedCalderon.WeakProblem WeightedCalderon.DistributionRegularity
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ} [NeZero d]

theorem exists_actual_schwartz_sobolev_plane_lift
    (Ω : Set (Space d)) [IsFiniteMeasure (SobolevSpace.domainMeasure d Ω)]
    (b : Space d → ℂ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (r : Space d → X n) (hr : ContDiff ℝ ∞ r) :
    ∃ Wr Wi : X n → WkpSpaceOn d 1 2 Ω,
      ContDiff ℝ ∞ Wr ∧ ContDiff ℝ ∞ Wi ∧
      (∀ ξ,(wkpBaseCoordinateCLM (Wr ξ) : Space d → ℝ)
        =ᵐ[SobolevSpace.domainMeasure d Ω] fun x =>
          (b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))).re) ∧
      (∀ ξ,(wkpBaseCoordinateCLM (Wi ξ) : Space d → ℝ)
        =ᵐ[SobolevSpace.domainMeasure d Ω] fun x =>
          (b x*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • r x⟫_ℝ : ℂ))).im) ∧
      ∀ f : 𝓢(X n,ℂ),
        Integrable (fun ξ => complexRealWeight ((𝓕 f) ξ) (Wr ξ) (Wi ξ)) ∧
        Integrable (fun ξ => complexRealWeight ((𝓕 f) ξ) (Wi ξ) (-Wr ξ)) ∧
        ((wkpBaseCoordinateCLM (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wr ξ) (Wi ξ)) :
          Space d → ℝ)=ᵐ[SobolevSpace.domainMeasure d Ω] fun x => (b x*f (r x)).re) ∧
        ((wkpBaseCoordinateCLM (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wi ξ) (-Wr ξ)) :
          Space d → ℝ)=ᵐ[SobolevSpace.domainMeasure d Ω] fun x => (b x*f (r x)).im) ∧
        (∀ T : WkpSpaceOn d 1 2 Ω →L[ℝ] ℝ,
          T (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wr ξ) (Wi ξ))=
            ∫ ξ,complexRealWeight ((𝓕 f) ξ) (T (Wr ξ)) (T (Wi ξ))) ∧
        (∀ T : WkpSpaceOn d 1 2 Ω →L[ℝ] ℝ,
          T (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wi ξ) (-Wr ξ))=
            ∫ ξ,complexRealWeight ((𝓕 f) ξ) (T (Wi ξ)) (T (-Wr ξ))) := by
  obtain ⟨Jr,Ji,hJr,hJi,hVr,hVi,hF⟩ :=
    exists_actual_schwartz_closed_plane_lift b hb hbc r hr
  let S := closedCoefficientSobolevCLM Ω 1
  let Wr := fun ξ => S (Jr ξ)
  let Wi := fun ξ => S (Ji ξ)
  refine ⟨Wr,Wi,S.contDiff.comp hJr,S.contDiff.comp hJi,?_,?_,?_⟩
  · intro ξ
    exact (closedCoefficientSobolevCLM_base_ae Ω (Jr ξ)).trans
      (Filter.Eventually.of_forall (hVr ξ))
  · intro ξ
    exact (closedCoefficientSobolevCLM_base_ae Ω (Ji ξ)).trans
      (Filter.Eventually.of_forall (hVi ξ))
  · intro f
    obtain ⟨hIr,hIi,hR,hI⟩ := hF f
    have hWr : Integrable (fun ξ => complexRealWeight ((𝓕 f) ξ) (Wr ξ) (Wi ξ)) := by
      simpa only [complexRealWeight,map_sub,map_smul] using S.integrable_comp hIr
    have hWi : Integrable (fun ξ => complexRealWeight ((𝓕 f) ξ) (Wi ξ) (-Wr ξ)) := by
      simpa only [complexRealWeight,map_sub,map_smul,map_neg] using S.integrable_comp hIi
    have hrInt : (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wr ξ) (Wi ξ))=
        S (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Jr ξ) (Ji ξ)) := by
      simpa only [complexRealWeight,map_sub,map_smul] using S.integral_comp_comm hIr
    have hiInt : (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Wi ξ) (-Wr ξ))=
        S (∫ ξ,complexRealWeight ((𝓕 f) ξ) (Ji ξ) (-Jr ξ)) := by
      simpa only [complexRealWeight,map_sub,map_smul,map_neg] using S.integral_comp_comm hIi
    refine ⟨hWr,hWi,?_,?_,?_,?_⟩
    · rw [hrInt]
      exact (closedCoefficientSobolevCLM_base_ae Ω _).trans
        (Filter.Eventually.of_forall hR)
    · rw [hiInt]
      exact (closedCoefficientSobolevCLM_base_ae Ω _).trans
        (Filter.Eventually.of_forall hI)
    · intro T
      exact integral_complexRealWeight_readout T _ _ _ hWr
    · intro T
      exact integral_complexRealWeight_readout T _ _ _ hWi

end WeightedCalderon.GreenSource
