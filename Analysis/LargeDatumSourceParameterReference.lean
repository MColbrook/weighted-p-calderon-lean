module
public import LargeDatumAllParameterReference

/-! Actual Sobolev source fields construct the full-parameter reference annulus.
The true H2 zero trace and smooth datum derive EVERY tangential center upper
bound from the SAME actual component amplitude. No center upper certificate,
pointwise unknown gradient, or desired annulus is supplied. The conclusion
is for the smooth datum reference and EVERY bounded normal parameter.
Author: Codex AI; trace-to-center construction is
adapted with attribution from LargeDatumReferenceRange. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_large_datum_all_parameter_reference_annulus {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (a Dnormal : ℝ) (ha : 0 < a) (hDn : 0 ≤ Dnormal) :
    ∃ κ D Cscale : ℝ,0 < κ ∧ κ ≤ D ∧ 1 ≤ D ∧ 0 < Cscale ∧
      ∀ W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ μ : ℝ,0 < μ → ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),
      0 < R0 → R0 ≤ 1/2 → Cscale*R0 ≤ μ →
      let P := joinTangentialNormal (z,0);
      ball P (2*R0) ⊆ K →
      a*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (2*R0) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
      ∀ x ∈ ball P R0,∀ t : ℝ,|t| ≤ Dnormal*μ →
        κ*μ ≤ ‖chartGradientMap E x
          (smoothTangentDatumField f (Fin.last m) x+t • EuclideanSpace.single (Fin.last m) 1)‖ ∧
        ‖chartGradientMap E x
          (smoothTangentDatumField f (Fin.last m) x+t • EuclideanSpace.single (Fin.last m) 1)‖ ≤ D*μ := by
  obtain ⟨κ,D,Cscale,hκ,hκD,hD,hCs,hAnn⟩ :=
    exists_actual_large_datum_all_parameter_reference_annulus E hE hEi K hK hKt f hf a Dnormal ha hDn
  refine ⟨κ,D,Cscale,hκ,hκD,hD,hCs,?_⟩
  intro W H hW hH μ hμ z R0 hR hRhalf hscale P hBall hLarge hCap
  have hPK : P ∈ K := hBall (mem_ball_self (by positivity : 0 < 2*R0))
  obtain ⟨D1,hD1,hCutoff⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound (n := m+1)
  obtain ⟨θ,hθ,hone,hθ01,_hθD⟩ := hCutoff P R0 (2*R0) hR (by linarith)
  have hθP : θ.toFun P=1 := hone P (mem_closedBall_self hR.le)
  have hCenter (i : Fin (m+1)) (hi : i ≠ Fin.last m) : |PDE.partialDeriv i f P| ≤ μ := by
    apply halfspace_tangential_datum_center_abs_le_of_local_component_bound
      W H hW f hf hH i ?_ (ball P (2*R0)) θ hθ hθ01 z hθP μ hμ.le (hCap i)
    intro he
    apply hi
    apply Fin.ext
    simpa [PDE.Common.lastIndex] using congrArg Fin.val he
  have hBallR : ball P R0 ⊆ K :=
    (ball_subset_ball (by linarith only [hR] : R0 ≤ 2*R0)).trans hBall
  exact hAnn μ hμ P R0 hPK hBallR hR (by linarith only [hRhalf]) hscale hCenter hLarge

end WeightedCalderon.CriticalRegularity
