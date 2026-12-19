module
public import ActualSingularGlobalH1Coupling

/-! Literal physical tensor pairing from TWO actual weighted L2 fields.
No global upper bound on the singular tensor is required. Genuine L2
pairing proves actual integrability and the exact Bochner integral.
Codex AI; kernel-checked tensor square-root inner
identity and pinned Mathlib L2 pairing are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physical_tensor_pairing_of_two_weighted_fields
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,0≤γ x)
    (X Y : Lp (Space (m+1)) 2 (WeightedCalderon.WeakProblem.domainMeasure D.carrier))
    (v w : Space (m+1) → Space (m+1))
    (hX : (fun x => tensorSqrt p (γ x) (a x) (v x))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier] X)
    (hY : (fun x => tensorSqrt p (γ x) (a x) (w x))
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier] Y) :
    Integrable (fun x => ⟪v x,fluxDerivative p (γ x) (a x) (w x)⟫_ℝ)
      (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
    ⟪X,Y⟫_ℝ = ∫ x,⟪v x,fluxDerivative p (γ x) (a x) (w x)⟫_ℝ
      ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier := by
  have hpoint : (fun x => ⟪X x,Y x⟫_ℝ)
      =ᵐ[WeightedCalderon.WeakProblem.domainMeasure D.carrier]
        fun x => ⟪v x,fluxDerivative p (γ x) (a x) (w x)⟫_ℝ := by
    filter_upwards [hX,hY,hγ] with x hx hy hγx
    rw [←hx,←hy]
    exact tensorSqrt_inner p (γ x) hp hγx (a x) (v x) (w x)
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) X Y).congr hpoint,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hpoint

end WeightedCalderon.PhysicalExterior
