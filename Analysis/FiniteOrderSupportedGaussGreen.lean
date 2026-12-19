module
public import SupportedGaussGreen

/-! Supported Gauss--Green for an ACTUAL global C1 flux, retaining the
true physical outward normal and surface measure. The scalar compact
probe is supported where the literal divergence vanishes. This finite
order version can use the genuinely constructed C2 kernel-column
extension, without assuming an ambient infinity extension of the bulk
kernel. The classical divergence premise is discharged separately from
the actual inverse equations before application to kernel columns.
Proof adapted with attribution from the accepted SupportedGaussGreen
assembly by Codex AI and PDEAtlas Team Apache-2.0
GaussGreen.Vector at immutable commit 5667695a5658fd715b2b0066e961f33fe056b258. -/
@[expose] public noncomputable section
namespace WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Topology Gradient
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

 theorem supported_C1_gaussGreen
    (D : SmoothBoundedDomain (m+1)) (U : Set (Space (m+1)))
    (F : Space (m+1) → Space (m+1)) (hF : ContDiff ℝ 1 F)
    (H : Space (m+1) → ℝ) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hHU : tsupport H ⊆ U)
    (hdiv : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ U,PDE.divergence F x=0) :
    letI := D.geometricAtlas
    IntegrableOn (fun x => ⟪F x,gradient H x⟫_ℝ) D.carrier ∧
      Integrable (fun x => H x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x)
        (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
      (∫ x in D.carrier,⟪F x,gradient H x⟫_ℝ)=
        ∫ x,H x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x
          ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier := by
  letI := D.geometricAtlas
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  let V : Space (m+1) → Space (m+1) := fun x => H x • F x
  have hz : ∀ x ∉ tsupport H,V x=0 := by
    intro x hx
    simp only [V,image_eq_zero_of_notMem_tsupport hx,zero_smul]
  have hV : ContDiff ℝ 1 V := (hH.of_le (by simp)).smul hF
  have heq : ∀ x ∈ D.carrier,PDE.divergence V x=⟪F x,gradient H x⟫_ℝ := by
    intro x hx
    by_cases hxK : x ∈ tsupport H
    · change PDE.divergence (fun y => H y • F y) x=_
      rw [PDE.Analysis.divergence_smul (hH.differentiable (by simp) x) (hF.differentiable_one x),
        hdiv x ⟨hx,hHU hxK⟩,mul_zero,add_zero,real_inner_comm,inner_gradient_left]
    · have hzero : V =ᶠ[𝓝 x] fun _ => (0 : Space (m+1)) := by
        filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hxK] with y hy
        exact hz y hy
      have hdz (i : Fin (m+1)) : fderiv ℝ (fun y => V y i) x=0 := by
        have he : (fun y => V y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          hzero.mono (fun y hy => congrArg (fun v : Space (m+1) => v i) hy)
        rw [he.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      simp only [PDE.divergence,PDE.partialDeriv,hdz,zero_apply,Finset.sum_const_zero]
      rw [real_inner_comm,inner_gradient_left,fderiv_of_notMem_tsupport ℝ hxK,zero_apply]
  have hbulk := SobolevSpace.Boundary.Flux.integrableOn_divergence (Ω := D.carrier) hV
  have hboundary := SobolevSpace.Trace.C1.integrable_normalFlux (Ω := D.carrier) hV.continuous.continuousOn
  have hnormal : SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) V=
      fun x => H x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x :=
    SobolevSpace.Trace.C1.normalFlux_smul H F
  have hboundary' : Integrable
      (fun x => H x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) F x)
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) := by
    rw [← hnormal]
    exact hboundary
  have heqae : PDE.divergence V =ᵐ[volume.restrict D.carrier]
      fun x => ⟪F x,gradient H x⟫_ℝ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact heq x hx
  refine ⟨hbulk.congr heqae,hboundary',?_⟩
  rw [← integral_congr_ae heqae,
    SobolevSpace.Boundary.Flux.integral_divergence_eq_normalFlux D.hasC1GraphBoundary hV,hnormal]

end WeightedCalderon.ConductivityMetric
