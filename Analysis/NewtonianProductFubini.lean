module
public import RieszOneUniformMass
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
/-! Actual absolute product integrability and Fubini for Newtonian-dominated
corrections. Uniform translated power masses construct the integrability;
it is not a premise. The final generic domination theorem retains genuine
AE measurability and the displayed pointwise/AE majorant, which downstream
Green/residual callers must derive. Mathlib Apache-2.0; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem inverse_distance_product_integrable_on_closedBall_prod
    (hn : 1≤n) (k : ℕ) (hk : k<n) (R : ℝ) (hR : 0≤R)
    (q : E) (hq : q∈closedBall (0 : E) R) :
    Integrable (fun p : E × E =>
      ((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹)
      ((volume.restrict (closedBall (0 : E) R)).prod
        (volume.restrict (closedBall (0 : E) R))) := by
  obtain ⟨I,hI,hMass⟩ := exists_uniform_inverse_distance_closedBall_mass hn k hk R hR
  let μ : Measure E := volume.restrict (closedBall (0 : E) R)
  let F : E × E → ℝ := fun p =>
    ((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹
  have hF : Measurable F := by dsimp only [F];fun_prop
  have hFm : AEStronglyMeasurable F (μ.prod μ) := hF.aestronglyMeasurable
  have hInner : ∀ᵐ y ∂μ,Integrable (fun x => F (x,y)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact ((hMass y hy).1).mul_const (((dist y q)^k)⁻¹)
  have hNormMeas : AEStronglyMeasurable
      (fun y => ∫ x,‖F (x,y)‖ ∂μ) μ := (hF.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable
  have hMajor : Integrable (fun y => I*((dist y q)^k)⁻¹) μ :=
    ((hMass q hq).1).const_mul I
  have hNormInt : Integrable (fun y => ∫ x,‖F (x,y)‖ ∂μ) μ := by
    apply hMajor.mono' hNormMeas
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    have he (x : E) : ‖F (x,y)‖=
        ((dist x y)^k)⁻¹*((dist y q)^k)⁻¹ := by
      change ‖((dist x y)^k)⁻¹*((dist y q)^k)⁻¹‖=_
      exact Real.norm_of_nonneg (by positivity)
    simp_rw [he]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hMass y hy).2 (by positivity)
  exact (integrable_prod_iff' hFm).mpr ⟨hInner,hNormInt⟩

theorem newtonian_dominated_integral_integral_swap
    (hn : 1≤n) (k : ℕ) (hk : k<n) (R : ℝ) (hR : 0≤R)
    (q : E) (hq : q∈closedBall (0 : E) R)
    (f : E × E → ℝ) (C : ℝ) (hC : 0≤C)
    (hf : AEStronglyMeasurable f
      ((volume.restrict (closedBall (0 : E) R)).prod
        (volume.restrict (closedBall (0 : E) R))))
    (hbound : ∀ᵐ p ∂((volume.restrict (closedBall (0 : E) R)).prod
      (volume.restrict (closedBall (0 : E) R))),
      ‖f p‖≤C*(((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹)) :
    Integrable f ((volume.restrict (closedBall (0 : E) R)).prod
      (volume.restrict (closedBall (0 : E) R))) ∧
    (∫ x in closedBall (0 : E) R,∫ y in closedBall (0 : E) R,f (x,y))=
      ∫ y in closedBall (0 : E) R,∫ x in closedBall (0 : E) R,f (x,y) := by
  have hMajor := (inverse_distance_product_integrable_on_closedBall_prod
    hn k hk R hR q hq).const_mul C
  have hi := hMajor.mono' hf hbound
  exact ⟨hi,integral_integral_swap hi⟩

end WeightedCalderon.DistributionRegularity
