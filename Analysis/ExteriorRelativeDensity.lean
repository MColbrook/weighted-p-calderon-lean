module
public import ExteriorIntegralEnergy
public import CappedRelativeEnergy

/-! True relative global exterior energy retains the constitutive weight.
The positive scalar rho depends on the actual weak gradient. Principal
ellipticity uses rho*min(1,p-1), with no original-cap parameter outside rho.
Actual scalar-load Young absorption is divided by this strictly positive
weight; the normalized source term remains literal f^2/rho. No unknown
range or uniform positive floor for rho is asserted. Actual bounded powers
for each fixed regularization prove integrability, independently of the
later uniform relative estimate. Reuse attributed capped constitutive
calculus and genuine weak-testing densities; Codex AI.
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

 def exteriorRelativeQuadraticEnergy {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) : ℝ :=
    cappedConstitutiveWeight p ε L W x*exteriorQuadraticEnergy A r τ W x

 theorem cappedConstitutiveWeight_inverse {n : ℕ} {Ω : Set (Space n)}
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    cappedConstitutiveWeight (4-p) ε L W x=(cappedConstitutiveWeight p ε L W x)⁻¹ := by
  have he : (4-p-2)/2=-((p-2)/2) := by ring
  unfold cappedConstitutiveWeight
  rw [he,Real.rpow_neg (cappedGradientBase_pos ε L hε hL _).le]

 theorem exterior_relative_principal_density_lower {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    min 1 (p-1)*exteriorRelativeQuadraticEnergy p ε L A r τ W x ≤
      exteriorPrincipalDensity p ε L A r τ W x := by
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let ρ := cappedConstitutiveWeight p ε L W x
  let μ := min 1 (p-1)
  have hρ : 0 < ρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1
  have hμ : 0 < μ := lt_min (by norm_num) (by linarith)
  have hB (v : Space n) : (ρ*μ)*‖v‖^2 ≤ ⟪cappedRegularizedTensor p 1 ε L Q v,v⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [one_mul,ρ,μ,cappedConstitutiveWeight,Q] using
      (cappedRegularizedTensor_relative_bounds p 1 ε L (by norm_num) hε hL Q v).1
  have he := exterior_capped_gradient_full_principal_energy_lower
    (cappedRegularizedTensor p 1 ε L Q) (weakHessianMap W x) (ρ*μ)
    (mul_pos hρ hμ).le hB A r τ hr hτ Q
  simp only [weakHessianMap_single] at he
  convert! he using 1
  dsimp only [exteriorRelativeQuadraticEnergy,exteriorQuadraticEnergy,weakSecondEnergy,ρ,μ,Q]
  ring

 theorem exterior_relative_load_density_young {n : ℕ} {Ω : Set (Space n)}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (f : DerivLp n 2 Ω) (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    2*min 1 (p-1)*|exteriorLoadDensity f A r τ W x| ≤
      (min 1 (p-1))^2*exteriorRelativeQuadraticEnergy p ε L A r τ W x+
        (nativeExteriorPowerWeight A r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)+
          nativeExteriorPowerRank A r τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)*(n : ℝ)^2*
              ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖^2)*
                ((n : ℝ)*(f x)^2/cappedConstitutiveWeight p ε L W x) := by
  let ρ := cappedConstitutiveWeight p ε L W x
  let μ := min 1 (p-1)
  let C := nativeExteriorPowerWeight A r τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)+
    nativeExteriorPowerRank A r τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)*(n : ℝ)^2*
        ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖^2
  have hρ : 0 < ρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1
  have hμ : 0 < μ := lt_min (by norm_num) (by linarith)
  have he := exterior_load_density_young f (ρ*μ) (mul_pos hρ hμ) A r τ hr hτ W x
  have hleft : 2*(ρ*μ)*|exteriorLoadDensity f A r τ W x|=
      ρ*(2*μ*|exteriorLoadDensity f A r τ W x|) := by ring
  have hright : (ρ*μ)^2*exteriorQuadraticEnergy A r τ W x+C*((n : ℝ)*(f x)^2)=
      ρ*(μ^2*(ρ*exteriorQuadraticEnergy A r τ W x)+C*((n : ℝ)*(f x)^2/ρ)) := by
    field_simp [hρ.ne']
    <;> ring
  change 2*(ρ*μ)*|exteriorLoadDensity f A r τ W x| ≤
    (ρ*μ)^2*exteriorQuadraticEnergy A r τ W x+C*((n : ℝ)*(f x)^2) at he
  rw [hleft,hright] at he
  apply (mul_le_mul_iff_left₀ hρ).mp
  convert! he using 1 <;> dsimp only [exteriorRelativeQuadraticEnergy,ρ,μ,C] <;> ring

 theorem exterior_relative_quadratic_energy_integrable {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (W : WkpSpaceOn n 2 2 Ω)
    (hP : Integrable (exteriorPrincipalDensity p ε L A r τ W) (SobolevSpace.domainMeasure n Ω)) :
    Integrable (exteriorRelativeQuadraticEnergy p ε L A r τ W) (SobolevSpace.domainMeasure n Ω) := by
  have hE := exterior_quadratic_energy_integrable p ε L A r τ hp hε hL hr hτ W hP
  have hρm : AEStronglyMeasurable (cappedConstitutiveWeight p ε L W) (SobolevSpace.domainMeasure n Ω) :=
    (capped_constitutive_weight_contDiff p ε L hε hL).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)))
  exact hE.bdd_mul hρm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (cappedConstitutiveWeight_bounds p ε L hε hL W x).1]
    exact (cappedConstitutiveWeight_bounds p ε L hε hL W x).2)

 theorem exterior_normalized_source_power_integrable {n : ℕ} {Ω : Set (Space n)}
    (p ε L r τ : ℝ) (hε : 0 < ε) (hL : 0 < L) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω) :
    Integrable (fun x => cappedGradientBase 1 τ
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)^(r/2)*(f x)^2/
        cappedConstitutiveWeight p ε L W x) (SobolevSpace.domainMeasure n Ω) := by
  have hf := exterior_source_power_integrable r τ hr hτ W f
  have hρm : AEStronglyMeasurable (cappedConstitutiveWeight (4-p) ε L W) (SobolevSpace.domainMeasure n Ω) :=
    (capped_constitutive_weight_contDiff (4-p) ε L hε hL).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)))
  have hb : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,‖cappedConstitutiveWeight (4-p) ε L W x‖ ≤
      max (ε^(((4-p)-2)/2)) ((ε+L)^(((4-p)-2)/2)) := by
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (cappedConstitutiveWeight_bounds (4-p) ε L hε hL W x).1]
      exact (cappedConstitutiveWeight_bounds (4-p) ε L hε hL W x).2
  have he := hf.mul_bdd hρm hb
  simpa only [cappedConstitutiveWeight_inverse p ε L hε hL W,div_eq_mul_inv] using he

end WeightedCalderon.Extension
