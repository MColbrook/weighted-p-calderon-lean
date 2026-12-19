module
public import ActualSuperquadraticResidualGreenWindows
/-! Transfer the SAME-Q compact point-potential to an offdiagonally identified
patched kernel. The possible different diagonal conventions are handled by
the actual atomless Lebesgue restriction, including a pole inside the forcing
support. Integrability is transported together with the literal integral.
Codex AI; attributed actual coherent potential factory,
Mathlib atomless measure and integral congruence reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem actual_kernel_compact_potential_integrand_ae
    {n : ℕ} [NeZero n] (D : SmoothBoundedDomain n)
    (W : Set (Space n)) (H K : (Space n)×(Space n)→ℝ)
    (hEq : EqOn H K (OffDiagonal W))
    (f : SmoothTest D.carrier) (hf : tsupport (f : Space n→ℝ)⊆W)
    (x : Space n) (hx : x∈W) :
    (fun y => H (x,y)*f y)=ᵐ[SobolevSpace.domainMeasure n (D.carrier : Set (Space n))]
      (fun y => K (x,y)*f y) := by
  have hNe : ∀ᵐ y ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)), y≠x := by
    rw [ae_iff]
    simp [SobolevSpace.domainMeasure]
  filter_upwards [hNe] with y hy
  by_cases hyW : y∈W
  · rw [hEq ⟨hx,hyW,Ne.symm hy⟩]
  · have hz : f y=0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hyW (hf ht))
    rw [hz,mul_zero,mul_zero]

theorem actual_kernel_compact_point_potential_transfer
    {n : ℕ} [NeZero n] (D : SmoothBoundedDomain n)
    (W : Set (Space n)) (H K : (Space n)×(Space n)→ℝ)
    (hEq : EqOn H K (OffDiagonal W))
    (Q : DerivLp n 2 (D.carrier : Set (Space n)) →L[ℝ]
      Wkp0SpaceOn n 1 (2 : ENNReal) (D.carrier : Set (Space n)))
    (hPotential : ∀ f : SmoothTest D.carrier,tsupport (f : Space n→ℝ)⊆W →
      ∃ v : Space n→ℝ,ContDiffOn ℝ ∞ v W ∧
        v=ᵐ[SobolevSpace.domainMeasure n W]
          (baseCoordCLM (Q (nativeCompactTestSource (D.carrier : Set (Space n))
            (globalizeNativeTest f))) : Space n→ℝ) ∧
        ∀ x∈W,Integrable (fun y => K (x,y)*f y)
          (SobolevSpace.domainMeasure n (D.carrier : Set (Space n))) ∧
          (∫ y,K (x,y)*f y ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)))=v x) :
    ∀ f : SmoothTest D.carrier,tsupport (f : Space n→ℝ)⊆W →
      ∃ v : Space n→ℝ,ContDiffOn ℝ ∞ v W ∧
        v=ᵐ[SobolevSpace.domainMeasure n W]
          (baseCoordCLM (Q (nativeCompactTestSource (D.carrier : Set (Space n))
            (globalizeNativeTest f))) : Space n→ℝ) ∧
        ∀ x∈W,Integrable (fun y => H (x,y)*f y)
          (SobolevSpace.domainMeasure n (D.carrier : Set (Space n))) ∧
          (∫ y,H (x,y)*f y ∂SobolevSpace.domainMeasure n (D.carrier : Set (Space n)))=v x := by
  intro f hf
  obtain ⟨v,hv,hQ,hPoint⟩ := hPotential f hf
  refine ⟨v,hv,hQ,?_⟩
  intro x hx
  have hAE := actual_kernel_compact_potential_integrand_ae D W H K hEq f hf x hx
  exact ⟨(hPoint x hx).1.congr hAE.symm,
    (integral_congr_ae hAE).trans (hPoint x hx).2⟩

end WeightedCalderon.PhysicalExterior
