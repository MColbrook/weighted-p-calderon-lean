module
public import NativeTensorFormIntegral
public import ExteriorWeakTestGradient

/-! Literal global tensor testing identity for genuine exterior H10 tests.
Actual bounded coefficient multiplication constructs every integrable
principal term. Actual L2 pairing constructs every integrable source term.
The true weak Hessian/test gradient identity and finite Bochner sums then
identify the literal principal/source densities and their integral equality.
No integral energy/regularity or integrability certificate is supplied.
The all-H10 component weak equation and actual test weak derivative formula
are explicit generic inputs, constructed from original source data by the
separate source constructors. Reuse attributed tensor-form/weak-Hessian
bridges, PDEAtlas L-infinity/L2 multipliers and Mathlib L2 integrals.
New assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

 def exteriorPrincipalDensity {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) : ℝ :=
    ∑ k : Fin n,⟪cappedRegularizedTensor p 1 ε L
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
      (wkpGradientCLM (partialDerivCLM k W) x),weakHessianMap W x
      (fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ : Space n → Space n))
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (EuclideanSpace.single k 1))⟫_ℝ

 def exteriorLoadDensity {n : ℕ} {Ω : Set (Space n)}
    (f : DerivLp n 2 Ω) (A r τ : ℝ) (W : WkpSpaceOn n 2 2 Ω) (x : Space n) : ℝ :=
    f x * ∑ k : Fin n,(weakHessianMap W x
      (fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ : Space n → Space n))
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
        (EuclideanSpace.single k 1))) k

 theorem exterior_weak_testing_integral_identity {n : ℕ} {Ω : Set (Space n)}
    (p ε L A r τ : ℝ) (hε : 0 < ε) (hL : 0 < L) (hτ : 0 < τ)
    (W : WkpSpaceOn n 2 2 Ω)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (f : DerivLp n 2 Ω)
    (hB : ∀ i j,(B i j : Space n → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω]
      fun x => PDE.Analysis.jacobianMatrix (cappedRegularizedFlux p 1 ε L)
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (heq : ∀ (k : Fin n) (v : H10SpaceOn n Ω),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) v=
        -⟪f,derivCoordCLM k v⟫_ℝ)
    (T : Fin n → H10SpaceOn n Ω)
    (hDT : ∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,∀ k j,
      wkpCoordinateCLM (singleDerivIndex n j) (T k).val x=
        fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ : Space n → Space n))
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM j W) x) k) :
    Integrable (exteriorPrincipalDensity p ε L A r τ W) (SobolevSpace.domainMeasure n Ω) ∧
      Integrable (exteriorLoadDensity f A r τ W) (SobolevSpace.domainMeasure n Ω) ∧
      (∫ x,exteriorPrincipalDensity p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω)=
        -(∫ x,exteriorLoadDensity f A r τ W x ∂SobolevSpace.domainMeasure n Ω) := by
  let Q := fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x
  let S := fun x => fderiv ℝ (nativeExteriorFlux A
    (cappedRegularizedFlux (r+2) 1 1 τ : Space n → Space n)) (Q x)
  let Pk := fun k : Fin n => fun x =>
    ⟪cappedRegularizedTensor p 1 ε L (Q x) (wkpGradientCLM (partialDerivCLM k W) x),
      weakHessianMap W x (S x (EuclideanSpace.single k 1))⟫_ℝ
  let Lk := fun k : Fin n => fun x => f x*(weakHessianMap W x (S x (EuclideanSpace.single k 1))) k
  have hgrad := exterior_test_gradient_eq_weakHessian_ae W A r τ hτ T hDT
  have hcoord := ae_all_iff.2 (fun k : Fin n => wkpGradientCLM_apply_ae (T k).val)
  have hP (k : Fin n) := capped_interior_form_eq_tensor p ε L hε hL Q B hB (partialDerivCLM k W) (T k)
  have hPk (k : Fin n) : (fun x =>
      ⟪cappedRegularizedTensor p 1 ε L (Q x) (wkpGradientCLM (partialDerivCLM k W) x),
        wkpGradientCLM (T k).val x⟫_ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω] Pk k := by
    filter_upwards [hgrad] with x hx
    exact congrArg (fun v : Space n =>
      ⟪cappedRegularizedTensor p 1 ε L (Q x) (wkpGradientCLM (partialDerivCLM k W) x),v⟫_ℝ) (hx k)
  have hPi (k : Fin n) : Integrable (Pk k) (SobolevSpace.domainMeasure n Ω) := (hP k).1.congr (hPk k)
  have hPf (k : Fin n) :
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) (T k)=
        ∫ x,Pk k x ∂SobolevSpace.domainMeasure n Ω :=
    (hP k).2.trans (integral_congr_ae (hPk k))
  have hLrep (k : Fin n) : (fun x => ⟪f x,derivCoordCLM k (T k) x⟫_ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] Lk k := by
    filter_upwards [hgrad,hcoord] with x hx hc
    have he := congrArg (fun z : Space n => z k) (hx k)
    rw [hc k k] at he
    change (T k).val.val (singleDerivIndex n k) x=(weakHessianMap W x (S x (EuclideanSpace.single k 1))) k at he
    change ⟪f x,derivCoordCLM k (T k) x⟫_ℝ=f x*(weakHessianMap W x (S x (EuclideanSpace.single k 1))) k
    simp only [RCLike.inner_apply,conj_trivial]
    change ((T k).val.val (singleDerivIndex n k) x)*f x=_
    rw [he]
    ring
  have hLi (k : Fin n) : Integrable (Lk k) (SobolevSpace.domainMeasure n Ω) :=
    (L2.integrable_inner (𝕜 := ℝ) f (derivCoordCLM k (T k))).congr (hLrep k)
  have hLf (k : Fin n) : ⟪f,derivCoordCLM k (T k)⟫_ℝ=
      ∫ x,Lk k x ∂SobolevSpace.domainMeasure n Ω := by
    rw [L2.inner_def]
    exact integral_congr_ae (hLrep k)
  have hpSum : Integrable (fun x => ∑ k : Fin n,Pk k x) (SobolevSpace.domainMeasure n Ω) :=
    integrable_finsetSum Finset.univ (fun k hk => hPi k)
  have hlSum : Integrable (fun x => ∑ k : Fin n,Lk k x) (SobolevSpace.domainMeasure n Ω) :=
    integrable_finsetSum Finset.univ (fun k hk => hLi k)
  have hPD : exteriorPrincipalDensity p ε L A r τ W=fun x => ∑ k : Fin n,Pk k x := rfl
  have hLD : exteriorLoadDensity f A r τ W=fun x => ∑ k : Fin n,Lk k x := by
    funext x
    exact Finset.mul_sum _ _ _
  refine ⟨hPD.symm ▸ hpSum,hLD.symm ▸ hlSum,?_⟩
  rw [hPD,hLD,integral_finsetSum _ (fun k hk => hPi k),integral_finsetSum _ (fun k hk => hLi k)]
  calc
    (∑ k : Fin n,∫ x,Pk k x ∂SobolevSpace.domainMeasure n Ω)=
        ∑ k : Fin n,interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) (T k) :=
      Finset.sum_congr rfl (fun k hk => (hPf k).symm)
    _ = ∑ k : Fin n,-⟪f,derivCoordCLM k (T k)⟫_ℝ := Finset.sum_congr rfl (fun k hk => heq k (T k))
    _ = _ := by simp only [hLf,Finset.sum_neg_distrib]

end WeightedCalderon.Extension
