module
public import GlobalExteriorWeakIdentity
public import ExteriorCappedBudget
public import CappedGradientCaccioppoliIntegrability

/-! Actual exterior-test quadratic density and scalar divergence-load absorption.
The weak Hessian is built from genuine H2 weak derivatives. Its true finite
basis columns, rather than a classical Hessian certificate, identify the
pointwise principal floor and the scalar L2 divergence-load contraction.
All real powers and zero-vector branches retain the actual capped maps.
Reuse attributed finite Hilbert radial estimates and actual native H2 rows;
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

 def exteriorQuadraticEnergy {n : ℕ} {Ω : Set (Space n)}
    (A r τ : ℝ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) : ℝ :=
    let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
    nativeExteriorPowerWeight A r τ Q * weakSecondEnergy W x+
      nativeExteriorPowerRank A r τ Q * ‖weakHessianMap W x Q‖^2

 theorem exterior_quadratic_energy_nonneg {n : ℕ} {Ω : Set (Space n)}
    (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    0 ≤ exteriorQuadraticEnergy A r τ W x := by
  have hα := nativeExteriorPowerWeight_nonneg A r τ hτ
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hβ := nativeExteriorPowerRank_nonneg A r τ hr hτ
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hS : 0 ≤ weakSecondEnergy W x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact add_nonneg (mul_nonneg hα hS) (mul_nonneg hβ (sq_nonneg _))

 theorem exterior_principal_density_lower {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (hr : 0 ≤ r) (hτ : 0 < τ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    cappedLowerConstant p 1 ε L * exteriorQuadraticEnergy A r τ W x ≤
      exteriorPrincipalDensity p ε L A r τ W x := by
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  have hθ := (cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL).le
  have hB (v : Space n) : cappedLowerConstant p 1 ε L*‖v‖^2 ≤
      ⟪cappedRegularizedTensor p 1 ε L Q v,v⟫_ℝ := by
    rw [real_inner_comm]
    exact (cappedRegularizedTensor_global_bounds p 1 ε L hp (by norm_num) hε hL Q v).1
  have he := exterior_capped_gradient_full_principal_energy_lower
    (cappedRegularizedTensor p 1 ε L Q) (weakHessianMap W x)
    (cappedLowerConstant p 1 ε L) hθ hB A r τ hr hτ Q
  simpa only [exteriorQuadraticEnergy,weakSecondEnergy,weakHessianMap_single,
    exteriorPrincipalDensity,Q] using he

 theorem exterior_load_density_young {n : ℕ} {Ω : Set (Space n)}
    (f : DerivLp n 2 Ω) (θ : ℝ) (hθ : 0 < θ)
    (A r τ : ℝ) (hr : 0 ≤ r) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω) (x : Space n) :
    2*θ*|exteriorLoadDensity f A r τ W x| ≤
      θ^2*exteriorQuadraticEnergy A r τ W x+
        (nativeExteriorPowerWeight A r τ
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)+
          nativeExteriorPowerRank A r τ
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)*(n : ℝ)^2*
              ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖^2)*
                ((n : ℝ)*(f x)^2) := by
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let S := fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ : Space n → Space n)) Q
  let F : Fin n → Space n := fun i => f x • EuclideanSpace.single i 1
  have he := exterior_capped_vector_load_young F (weakHessianMap W x) θ hθ A r τ hr hτ Q
  have hload : (∑ i : Fin n,⟪F i,weakHessianMap W x (S (EuclideanSpace.single i 1))⟫_ℝ)=
      exteriorLoadDensity f A r τ W x := by
    simp only [F,real_inner_smul_left,EuclideanSpace.inner_single_left,conj_trivial,one_mul]
    exact (Finset.mul_sum _ _ _).symm
  have hBasis (i : Fin n) : ‖(EuclideanSpace.single i 1 : Space n)‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_single_left,conj_trivial,one_mul,
      PiLp.single_apply]
    rfl
  have hFn : (∑ i : Fin n,‖F i‖^2)=(n : ℝ)*(f x)^2 := by
    simp only [F,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hBasis,mul_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hload,hFn] at he
  simpa only [exteriorQuadraticEnergy,weakSecondEnergy,weakHessianMap_single,Q] using he

 theorem nativeExteriorPowerWeight_continuous {n : ℕ} (A r τ : ℝ) (hτ : 0 < τ) :
    Continuous (nativeExteriorPowerWeight (n := n) A r τ) :=
  (nativeExteriorGate_smooth A).continuous.mul (capped_test_power_contDiff r τ hτ).continuous

 theorem nativeExteriorPowerRank_continuous {n : ℕ} (A r τ : ℝ) (hτ : 0 < τ) :
    Continuous (nativeExteriorPowerRank (n := n) A r τ) := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hsm.continuous_deriv (by simp)
  have hns : ContDiff ℝ ∞ (fun a : Space n => ‖a‖^2) := contDiff_norm_sq ℝ
  have hn : Continuous (fun a : Space n => ‖a‖^2) := hns.continuous
  have hb : Continuous (cappedGradientBase 1 τ : Space n → ℝ) := by
    unfold cappedGradientBase
    exact continuous_const.add ((continuous_const.mul hn).div (continuous_const.add hn)
      (fun a => (add_pos_of_pos_of_nonneg hτ (sq_nonneg ‖a‖)).ne'))
  have hw := (capped_test_power_contDiff (E := Space n) r τ hτ).continuous
  have hden (a : Space n) : (τ+‖a‖^2)^2*cappedGradientBase 1 τ a ≠ 0 := by
    have hpos := cappedGradientBase_pos 1 τ (by norm_num) hτ a
    have hp : 0 < (τ+‖a‖^2)^2*cappedGradientBase 1 τ a := by positivity
    exact hp.ne'
  exact (((nativeExteriorGate_smooth A).continuous.mul
    (((hw.mul continuous_const).mul continuous_const).div
      (((continuous_const.add hn).pow 2).mul hb) hden))).add
        ((continuous_const.mul (hd.comp (hn.sub continuous_const))).mul hw)

 theorem exterior_quadratic_energy_aestronglyMeasurable {n : ℕ} {Ω : Set (Space n)}
    (A r τ : ℝ) (hτ : 0 < τ) (W : WkpSpaceOn n 2 2 Ω) :
    AEStronglyMeasurable (exteriorQuadraticEnergy A r τ W) (SobolevSpace.domainMeasure n Ω) := by
  let Q := wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)
  have hα := (nativeExteriorPowerWeight_continuous (n := n) A r τ hτ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Q)
  have hβ := (nativeExteriorPowerRank_continuous (n := n) A r τ hτ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Q)
  have hHQ : AEStronglyMeasurable (fun x => weakHessianMap W x (Q x))
      (SobolevSpace.domainMeasure n Ω) := by
    simp_rw [weakHessianMap_apply]
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    exact ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Q)).smul
      (Lp.aestronglyMeasurable (wkpGradientCLM (partialDerivCLM i W)))
  exact (hα.mul (weakSecondEnergy_integrable W).aestronglyMeasurable).add (hβ.mul (hHQ.norm.pow 2))

end WeightedCalderon.Extension
