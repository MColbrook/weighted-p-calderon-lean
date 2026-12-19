module
public import ExteriorQuadraticDensity

/-! Genuine global integral energy from the literal weak-testing identity.
The quadratic energy is measurable and dominated by the actual integrable
principal density. Bounded actual test powers times the L2 source are
integrable without any gradient range hypothesis. Actual pointwise Young
absorption, Bochner integral monotonicity and the proved identity give the
full energy, including its positive radial term, with a constant uniform
in the TEST cap. Original capped PDE ellipticity dependence is displayed.
Reuse Mathlib L2/Bochner domination and attributed actual tensor estimates;
new assembly Codex AI.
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

 theorem exterior_source_power_integrable {n : ℕ} {Ω : Set (Space n)}
    (r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω) :
    Integrable (fun x => cappedGradientBase 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r/2)*(f x)^2)
        (SobolevSpace.domainMeasure n Ω) := by
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)
  have hf : Integrable (fun x => (f x)^2) (SobolevSpace.domainMeasure n Ω) := by
    simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
      (L2.integrable_inner (𝕜 := ℝ) f f)
  have hwm := (capped_test_power_contDiff (E := Space n) r τ hτ).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable Q)
  apply (hf.const_mul ((1+τ)^(r/2))).mono_nonneg (hwm.mul hf.aestronglyMeasurable)
  · exact Eventually.of_forall (fun x => mul_nonneg (capped_test_power_bounds r τ hr hτ (Q x)).1 (sq_nonneg _))
  · exact Eventually.of_forall (fun x => mul_le_mul_of_nonneg_right
      (capped_test_power_bounds r τ hr hτ (Q x)).2 (sq_nonneg _))

 theorem exterior_quadratic_energy_integrable {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (W : WkpSpaceOn n 2 2 Ω)
    (hP : Integrable (exteriorPrincipalDensity p ε L A r τ W) (SobolevSpace.domainMeasure n Ω)) :
    Integrable (exteriorQuadraticEnergy A r τ W) (SobolevSpace.domainMeasure n Ω) := by
  let θ := cappedLowerConstant p 1 ε L
  have hθ : 0 < θ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  apply (hP.const_mul θ⁻¹).mono_nonneg (exterior_quadratic_energy_aestronglyMeasurable A r τ hτ W)
  · exact Eventually.of_forall (exterior_quadratic_energy_nonneg A r τ hr hτ W)
  · exact Eventually.of_forall fun x => by
      calc
        exteriorQuadraticEnergy A r τ W x=θ⁻¹*(θ*exteriorQuadraticEnergy A r τ W x) := by
          rw [← mul_assoc,inv_mul_cancel₀ hθ.ne',one_mul]
        _ ≤ θ⁻¹*exteriorPrincipalDensity p ε L A r τ W x :=
          mul_le_mul_of_nonneg_left (exterior_principal_density_lower p ε L A r τ hp hε hL hr hτ W x)
            (inv_nonneg.mpr hθ.le)

 theorem exists_exterior_global_integral_energy_bound :
    ∃ D : ℝ,0 < D ∧ ∀ {n : ℕ} {Ω : Set (Space n)}
      (p ε L A r τ : ℝ),1 < p → 0 < ε → 0 < L → 0 ≤ A → 0 ≤ r → 0 < τ →
      ∀ (W : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω),
      Integrable (exteriorPrincipalDensity p ε L A r τ W) (SobolevSpace.domainMeasure n Ω) →
      Integrable (exteriorLoadDensity f A r τ W) (SobolevSpace.domainMeasure n Ω) →
      ((∫ x,exteriorPrincipalDensity p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω)=
        -(∫ x,exteriorLoadDensity f A r τ W x ∂SobolevSpace.domainMeasure n Ω)) →
      Integrable (exteriorQuadraticEnergy A r τ W) (SobolevSpace.domainMeasure n Ω) ∧
      Integrable (fun x => cappedGradientBase 1 τ
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r/2)*(f x)^2)
          (SobolevSpace.domainMeasure n Ω) ∧
      (cappedLowerConstant p 1 ε L)^2 *
        (∫ x,exteriorQuadraticEnergy A r τ W x ∂SobolevSpace.domainMeasure n Ω) ≤
      (n : ℝ)*(1+(n : ℝ)^2*(r+2*D*(A+1)))*
        (∫ x,cappedGradientBase 1 τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ^ (r/2)*(f x)^2
            ∂SobolevSpace.domainMeasure n Ω) := by
  obtain ⟨D,hD,hbudget⟩ := exists_exterior_capped_load_weight_budget
  refine ⟨D,hD,?_⟩
  intro n Ω p ε L A r τ hp hε hL hA hr hτ W f hP hLInt hidentity
  let θ := cappedLowerConstant p 1 ε L
  let C := (n : ℝ)*(1+(n : ℝ)^2*(r+2*D*(A+1)))
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)
  let cost := fun x => cappedGradientBase 1 τ (Q x)^(r/2)*(f x)^2
  have hθ : 0 < θ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  have hE := exterior_quadratic_energy_integrable p ε L A r τ hp hε hL hr hτ W hP
  have hcost : Integrable cost (SobolevSpace.domainMeasure n Ω) := exterior_source_power_integrable r τ hr hτ W f
  refine ⟨hE,hcost,?_⟩
  have hpoint (x : Space n) :
      2*θ*(-exteriorLoadDensity f A r τ W x) ≤
        θ^2*exteriorQuadraticEnergy A r τ W x+C*cost x := by
    have hy := exterior_load_density_young f θ hθ A r τ hr hτ W x
    have hb := hbudget A r τ hA hr hτ (Q x)
    have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (f x)))
    have hy' := hy.trans (add_le_add le_rfl hb')
    have hleft := mul_le_mul_of_nonneg_left (neg_le_abs (exteriorLoadDensity f A r τ W x))
      (by positivity : 0 ≤ 2*θ)
    have ht := hleft.trans hy'
    convert! ht using 1 <;> dsimp only [C,cost] <;> ring
  have hlower : θ*(∫ x,exteriorQuadraticEnergy A r τ W x ∂SobolevSpace.domainMeasure n Ω) ≤
      -(∫ x,exteriorLoadDensity f A r τ W x ∂SobolevSpace.domainMeasure n Ω) := by
    have hm := integral_mono_ae (hE.const_mul θ) hP
      (Eventually.of_forall (exterior_principal_density_lower p ε L A r τ hp hε hL hr hτ W))
    rw [integral_const_mul,hidentity] at hm
    exact hm
  have hupper := integral_mono_ae (hLInt.neg.const_mul (2*θ))
    ((hE.const_mul (θ^2)).add (hcost.const_mul C)) (Eventually.of_forall hpoint)
  change (∫ x,2*θ*(-exteriorLoadDensity f A r τ W x) ∂SobolevSpace.domainMeasure n Ω) ≤
    (∫ x,θ^2*exteriorQuadraticEnergy A r τ W x+C*cost x ∂SobolevSpace.domainMeasure n Ω) at hupper
  rw [integral_add (hE.const_mul (θ^2)) (hcost.const_mul C),
    integral_const_mul,integral_neg,integral_const_mul,integral_const_mul] at hupper
  have hm := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 2*θ)
  change θ^2*(∫ x,exteriorQuadraticEnergy A r τ W x ∂SobolevSpace.domainMeasure n Ω) ≤
    C*(∫ x,cost x ∂SobolevSpace.domainMeasure n Ω)
  nlinarith only [hm,hupper]

end WeightedCalderon.Extension
