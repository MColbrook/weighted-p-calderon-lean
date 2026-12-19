module
public import ExteriorWeightedDerivative

/-! True weak-gradient energy for the actual global H10 half-power graphs.
The real weak chain rule supplies rows. A finite transpose/sum identity
and genuine weak Hessian symmetry give the squared derivative energy.
The actual gated-map derivative estimate is then summed and bounded by
the retained relative quadratic energy, with no classical Hessian or
unknown gradient band. Constants are uniform in all original/TEST caps.
Reuse attributed real weak H2 row commutation and actual radial calculus;
new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000

 theorem exterior_weighted_graph_gradient_energy_ae {n : ℕ} {Ω : Set (Space n)}
    (D : ℝ) (hD : 0 < D)
    (hd : ∀ t : ℝ,0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ D)
    (p ε L A r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (G : Fin n → H10SpaceOn n Ω)
    (hDG : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,∀ j k,
      wkpCoordinateCLM (singleDerivIndex n k) (G j).val x=
        fderiv ℝ (nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ : Space n → Space n))
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (wkpGradientCLM (partialDerivCLM k W) x) j) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,
      (∑ j : Fin n,‖wkpGradientCLM (G j).val x‖^2) ≤
        (2*(cappedPowerFactor p r)^2+4*D*(A+1))*
          exteriorRelativeQuadraticEnergy p ε L A r τ W x := by
  have hgrad := ae_all_iff.2 (fun j : Fin n => wkpGradientCLM_apply_ae (G j).val)
  filter_upwards [hgrad,hDG,weakHessianMap_symmetric_ae W] with x hg hdG hHsym
  let a := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let H := weakHessianMap W x
  let J := (nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ : Space n → Space n))
  let ρ := cappedConstitutiveWeight p ε L W x
  let α := nativeExteriorPowerWeight A r τ a
  let β := nativeExteriorPowerRank A r τ a
  let c0 := 2*(cappedPowerFactor p r)^2
  let c1 := 4*D*(A+1)
  let E0 := ρ*α*(∑ k : Fin n,‖H (EuclideanSpace.single k 1)‖^2)
  let E1 := ρ*β*‖H a‖^2
  have hρ : 0 ≤ ρ := (cappedConstitutiveWeight_bounds p ε L hε hL W x).1.le
  have hα : 0 ≤ α := nativeExteriorPowerWeight_nonneg A r τ hτ a
  have hβ : 0 ≤ β := nativeExteriorPowerRank_nonneg A r τ hr hτ a
  have hc0 : 0 ≤ c0 := by dsimp only [c0];positivity
  have hc1 : 0 ≤ c1 := by dsimp only [c1];positivity
  have hE0 : 0 ≤ E0 := mul_nonneg (mul_nonneg hρ hα) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hE1 : 0 ≤ E1 := mul_nonneg (mul_nonneg hρ hβ) (sq_nonneg _)
  have hsum : (∑ j : Fin n,‖wkpGradientCLM (G j).val x‖^2)=
      ∑ k : Fin n,‖fderiv ℝ J a (H (EuclideanSpace.single k 1))‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [H,weakHessianMap_single,J,a] using congrArg (fun z : ℝ => z^2) ((hg j k).trans (hdG j k))
  have hinner (k : Fin n) : ⟪a,H (EuclideanSpace.single k 1)⟫_ℝ=(H a) k := by
    rw [← hHsym a (EuclideanSpace.single k 1)]
    simp only [H,EuclideanSpace.inner_single_right,conj_trivial,one_mul]
  have hinnerSum : (∑ k : Fin n,⟪a,H (EuclideanSpace.single k 1)⟫_ℝ ^ 2)=‖H a‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl (fun k hk => congrArg (fun z : ℝ => z^2) (hinner k))
  have hpoint := Finset.sum_le_sum (s := Finset.univ) (fun k hk =>
    exterior_weighted_power_fderiv_norm_sq_le D hD hd p ε L A r τ hp hε hL hA hr hτ a (H (EuclideanSpace.single k 1)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hinnerSum] at hpoint
  have hpoint' : (∑ k : Fin n,‖fderiv ℝ J a (H (EuclideanSpace.single k 1))‖^2) ≤ c0*E0+c1*E1 := by
    convert! hpoint using 1 <;> (try dsimp only [c0,c1,E0,E1,ρ,cappedConstitutiveWeight,a]) <;> ring
  calc
    (∑ j : Fin n,‖wkpGradientCLM (G j).val x‖^2)=
      ∑ k : Fin n,‖fderiv ℝ J a (H (EuclideanSpace.single k 1))‖^2 := hsum
    _ ≤ c0*E0+c1*E1 := hpoint'
    _ ≤ (c0+c1)*(E0+E1) := by nlinarith only [mul_nonneg hc0 hE1,mul_nonneg hc1 hE0]
    _ = _ := by
      dsimp only [c0,c1,E0,E1,exteriorRelativeQuadraticEnergy,exteriorQuadraticEnergy,weakSecondEnergy,ρ,α,β,a]
      simp only [H,weakHessianMap_single]
      ring

end WeightedCalderon.Extension
