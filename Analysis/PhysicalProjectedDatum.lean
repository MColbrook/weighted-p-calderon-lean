module
public import AEOwnProjectedAffineValue
public import SecondOrderBallCutoffs
public import PDE.Spaces.Sobolev.Boundary.Geometry.TangentialNormal
import Mathlib.Tactic

/-! An ACTUAL smooth compact realization of the NONLINEAR physical projected datum.
T and S are genuine smooth maps (later the chart and inverse chart). The literal
scalar F=ζ*(f0 composed S composed zero-normal projection composed T) is smooth
and compactly supported. P=id in the proved AE tolerance acts on this scalar F;
the physical projection is NEVER asserted linear. Constants precede all measures,
unknowns, interior centres/radii and local amplitudes.
Codex AI, using attributed Mathlib/PDEAtlas calculus. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace
open SobolevSpace.Trace.HalfSpace
open scoped NNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

theorem physical_projected_datum_smooth_compact {m : ℕ}
    (T S : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (ζ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤) :
    let F := fun x => ζ x*f0 (S (joinTangentialNormal ((splitTangentialNormal (T x)).1,0)))
    ContDiff ℝ ∞ F ∧ HasCompactSupport F := by
  intro F
  have hSplit : ContDiff ℝ ∞ (fun x => splitTangentialNormal (T x)) :=
    (tangentialNormalContinuousLinearEquiv (n := m)).contDiff.comp hT
  have hProject : ContDiff ℝ ∞ (fun x =>
      joinTangentialNormal ((splitTangentialNormal (T x)).1,0)) :=
    (tangentialNormalContinuousLinearEquiv (n := m)).symm.contDiff.comp
      (hSplit.fst.prodMk contDiff_const)
  have hDatum := hf0.comp (hS.comp hProject)
  exact ⟨ζ.contDiff.mul hDatum,ζ.hasCompactSupport.mul_right⟩

theorem exists_uniform_physical_projected_ae_affine_value_tolerance {m : ℕ}
    (T S : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hT : ContDiff ℝ ∞ T) (hS : ContDiff ℝ ∞ S)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (ζ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (V : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hζ : ∀ x∈V,ζ.toFun =ᶠ[nhds x] 1)
    (A η : ℝ) (hA : 0<A) (hη : 0<η) :
    let F := fun x => ζ x*f0 (S (joinTangentialNormal ((splitTangentialNormal (T x)).1,0)))
    ∃ δ Cscale : ℝ,0<δ ∧ δ<1 ∧ 0<Cscale ∧
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin (m+1))))
      (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      (x : EuclideanSpace ℝ (Fin (m+1))) (r amp : ℝ),
      0<r → 0<amp → r≤amp/Cscale → ball x r⊆V →
      (∀ᵐ y ∂ν.restrict (ball x r),
        ‖u y-f0 (S (joinTangentialNormal ((splitTangentialNormal (T y)).1,0)))‖≤δ*amp*A*r) →
      ∀ᵐ y ∂ν.restrict (ball x r),
        ‖u y-F x-fderiv ℝ F x (y-x)‖≤η*amp*r := by
  intro F
  obtain ⟨hF,hFc⟩ := physical_projected_datum_smooth_compact T S hT hS f0 hf0 ζ
  obtain ⟨δ,Cscale,hδ,hδ1,hCscale,hUniform⟩ :=
    exists_uniform_ae_own_projected_affine_value_tolerance
      F hF hFc (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m+1)))) A η hA hη
  refine ⟨δ,Cscale,hδ,hδ1,hCscale,?_⟩
  intro ν u x r amp hr hamp hRadius hBall hValue
  have hValueF : ∀ᵐ y ∂ν.restrict (ball x r),
      ‖u y-F ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m+1)))) y)‖≤δ*amp*A*r := by
    filter_upwards [hValue,ae_restrict_mem isOpen_ball.measurableSet] with y hy hyBall
    have hζy : ζ y=1 := (hζ y (hBall hyBall)).self_of_nhds
    simpa only [ContinuousLinearMap.id_apply,F,hζy,one_mul] using hy
  have hh := hUniform ν u x r amp hr hamp hRadius hValueF
  simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_id] using hh

end WeightedCalderon.CriticalRegularity
