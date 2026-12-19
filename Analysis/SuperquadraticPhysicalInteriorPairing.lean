module
public import ActualSuperquadraticH1Variation

/-! Local physical-tensor identification of the exact interior L2 pairing.
The genuine test gradient vanishes away from the window on which the
global H1 representative has the exact weighted field. Thus no weighted
gradient identity is assumed off that window. Integrability of the
literal physical tensor term is proved from actual L2 pairing.
Codex AI; reuses the explicit kernel-checked
tensor square root and its exact inner-product identity. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem actual_superquadratic_interior_pairing_on_window
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (W : Set (Space (m+1))) (hW : IsOpen W)
    (X : Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier))
    (G : HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (V : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1))))
    (hX : (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM G x))
      =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1))) ∩ W)]
        (X : Space (m+1) → Space (m+1)))
    (hV : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,
      x∉W → wkpGradientCLM V x=0) :
    Integrable (fun x => ⟪wkpGradientCLM G x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM V x)⟫_ℝ)
        (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
    ⟪X,actualSuperquadraticGradient D hp γ a hγ ha V⟫_ℝ =
      ∫ x,⟪wkpGradientCLM G x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM V x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier := by
  have hX' : (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM G x))
      =ᵐ[(WeightedCalderon.WeakProblem.domainMeasure D.carrier).restrict W]
        (X : Space (m+1) → Space (m+1)) := by
    simpa only [WeightedCalderon.WeakProblem.domainMeasure,
      Measure.restrict_restrict hW.measurableSet,inter_comm] using hX
  have hXi := (ae_restrict_iff' hW.measurableSet).mp hX'
  have hpoint :
      (fun x => ⟪X x,actualSuperquadraticGradient D hp γ a hγ ha V x⟫_ℝ)
        =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
      (fun x => ⟪wkpGradientCLM G x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM V x)⟫_ℝ) := by
    filter_upwards [actualSuperquadraticGradient_apply_ae D hp γ a hγ ha V,
      hXi,hV,smoothWeight_nonneg_ae D hγ] with x hTx hXx hVx hγx
    rw [hTx]
    by_cases hx : x∈W
    · rw [←hXx hx]
      exact tensorSqrt_inner p (γ x) (by linarith) hγx (a x)
        (wkpGradientCLM G x) (wkpGradientCLM V x)
    · rw [hVx hx]
      simp only [map_zero,inner_zero_right]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) X
    (actualSuperquadraticGradient D hp γ a hγ ha V)).congr hpoint,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hpoint

end WeightedCalderon.PhysicalExterior
