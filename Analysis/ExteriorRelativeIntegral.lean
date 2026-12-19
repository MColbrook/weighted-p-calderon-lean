module
public import ExteriorRelativeDensity

/-! Actual global relative exterior energy with original-cap-free outside factors.
The true source remains f^2/rho inside the integral. The identity is a
proved literal weak-testing intermediary, not a desired energy estimate.
For each fixed original cap all integrability is proved from real L2 and
actual bounded constitutive powers. Relative coercivity and pointwise
Young absorption give an outside factor depending only on dimension,
power, source exterior level and the single smooth-transition slope bound.
The separate source bridge reduces f^2/rho using only the actual Db load.
Reuse actual capped tensor/Bochner proofs; Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_exterior_relative_integral_energy_bound :
    ∃ D : ℝ,0 < D ∧ ∀ {n : ℕ} {Ω : Set (Space n)}
      (p ε L A r τ : ℝ),1 < p → 0 < ε → 0 < L → 0 ≤ A → 0 ≤ r → 0 < τ →
      ∀ (W : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω),
      Integrable (exteriorPrincipalDensity p ε L A r τ W) (SobolevSpace.domainMeasure n Ω) →
      Integrable (exteriorLoadDensity f A r τ W) (SobolevSpace.domainMeasure n Ω) →
      ((∫ x,exteriorPrincipalDensity p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω)=
        -(∫ x,exteriorLoadDensity f A r τ W x ∂SobolevSpace.domainMeasure n Ω)) →
      Integrable (exteriorRelativeQuadraticEnergy p ε L A r τ W) (SobolevSpace.domainMeasure n Ω) ∧
      Integrable (fun x => cappedGradientBase 1 τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)^(r/2)*(f x)^2/
          cappedConstitutiveWeight p ε L W x) (SobolevSpace.domainMeasure n Ω) ∧
      (min 1 (p-1))^2 *
        (∫ x,exteriorRelativeQuadraticEnergy p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω) ≤
      (n : ℝ)*(1+(n : ℝ)^2*(r+2*D*(A+1)))*
        (∫ x,cappedGradientBase 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)^(r/2)*(f x)^2/
            cappedConstitutiveWeight p ε L W x ∂SobolevSpace.domainMeasure n Ω) := by
  obtain ⟨D,hD,hbudget⟩ := exists_exterior_capped_load_weight_budget
  refine ⟨D,hD,?_⟩
  intro n Ω p ε L A r τ hp hε hL hA hr hτ W f hP hLInt hidentity
  let μ := min 1 (p-1)
  let C := (n : ℝ)*(1+(n : ℝ)^2*(r+2*D*(A+1)))
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)
  let cost := fun x => cappedGradientBase 1 τ (Q x)^(r/2)*(f x)^2/
    cappedConstitutiveWeight p ε L W x
  have hμ : 0 < μ := lt_min (by norm_num) (by linarith)
  have hE := exterior_relative_quadratic_energy_integrable p ε L A r τ hp hε hL hr hτ W hP
  have hcost : Integrable cost (SobolevSpace.domainMeasure n Ω) :=
    exterior_normalized_source_power_integrable p ε L r τ hε hL hr hτ W f
  refine ⟨hE,hcost,?_⟩
  have hpoint (x : Space n) :
      2*μ*(-exteriorLoadDensity f A r τ W x) ≤
        μ^2*exteriorRelativeQuadraticEnergy p ε L A r τ W x+C*cost x := by
    have hy := exterior_relative_load_density_young p ε L hp hε hL f A r τ hr hτ W x
    have hb := hbudget A r τ hA hr hτ (Q x)
    have hb' := mul_le_mul_of_nonneg_right hb
      (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (f x)))
        (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le)
    have hy' := hy.trans (add_le_add le_rfl hb')
    have hleft := mul_le_mul_of_nonneg_left (neg_le_abs (exteriorLoadDensity f A r τ W x))
      (by positivity : 0 ≤ 2*μ)
    have ht := hleft.trans hy'
    convert! ht using 1 <;> dsimp only [C,cost] <;> ring
  have hlower : μ*(∫ x,exteriorRelativeQuadraticEnergy p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω) ≤
      -(∫ x,exteriorLoadDensity f A r τ W x ∂SobolevSpace.domainMeasure n Ω) := by
    have hm := integral_mono_ae (hE.const_mul μ) hP
      (Eventually.of_forall (exterior_relative_principal_density_lower p ε L A r τ hp hε hL hr hτ W))
    rw [integral_const_mul,hidentity] at hm
    exact hm
  have hupper := integral_mono_ae (hLInt.neg.const_mul (2*μ))
    ((hE.const_mul (μ^2)).add (hcost.const_mul C)) (Eventually.of_forall hpoint)
  change (∫ x,2*μ*(-exteriorLoadDensity f A r τ W x) ∂SobolevSpace.domainMeasure n Ω) ≤
    (∫ x,μ^2*exteriorRelativeQuadraticEnergy p ε L A r τ W x+C*cost x ∂SobolevSpace.domainMeasure n Ω) at hupper
  rw [integral_add (hE.const_mul (μ^2)) (hcost.const_mul C),
    integral_const_mul,integral_neg,integral_const_mul,integral_const_mul] at hupper
  have hm := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 2*μ)
  change μ^2*(∫ x,exteriorRelativeQuadraticEnergy p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω) ≤
    C*(∫ x,cost x ∂SobolevSpace.domainMeasure n Ω)
  nlinarith only [hm,hupper]

end WeightedCalderon.Extension
