module
public import NoncriticalFluxDifferentiation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! Genuine scalar-parameter linearization of a spatial divergence jet.
Symmetry of the actual second Frechet derivative swaps the spatial and
parameter directions. Only two derivatives of the nonlinear flux and
first derivatives of the vector fields are used; no extra derivative of
the unknown, differentiated PDE or operator identification is assumed.
Codex AI; Mathlib Frechet chain/product and Schwarz theorem reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_flux_divergence_jet_parameter_derivative {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gamma : EuclideanSpace ℝ (Fin n) → ℝ)
    (G W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hJ : ContDiffAt ℝ 2 J (G x))
    (hgamma : DifferentiableAt ℝ gamma x)
    (hG : DifferentiableAt ℝ G x) (hW : DifferentiableAt ℝ W x) :
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin n,(
        PDE.partialDeriv i gamma x*J (G x+t • W x) i +
        gamma x*(fderiv ℝ J (G x+t • W x)
          (fderiv ℝ G x (EuclideanSpace.single i 1)+
            t • fderiv ℝ W x (EuclideanSpace.single i 1))) i))
      (PDE.divergence (fun y => gamma y • (fderiv ℝ J (G y) (W y))) x) 0 := by
  classical
  have hDJ : DifferentiableAt ℝ (fderiv ℝ J) (G x) :=
    (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hSymm := hJ.isSymmSndFDerivAt (by norm_num)
  let e (i : Fin n) := EuclideanSpace.single i (1 : ℝ)
  let L : ℝ := ∑ i : Fin n,(
    PDE.partialDeriv i gamma x*(fderiv ℝ J (G x) (W x)) i +
      gamma x*((fderiv ℝ (fderiv ℝ J) (G x) (W x))
        (fderiv ℝ G x (e i)) +
          fderiv ℝ J (G x) (fderiv ℝ W x (e i))) i)
  have hPath : HasDerivAt (fun t : ℝ => G x+t • W x) (W x) 0 := by
    simpa only [Pi.add_apply,zero_add,one_smul,id_eq] using! (hasDerivAt_const 0 (G x)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (W x))
  have hJAtPath : HasFDerivAt J (fderiv ℝ J (G x)) (G x+(0:ℝ) • W x) := by
    simpa only [zero_smul,add_zero] using (hJ.differentiableAt (by norm_num)).hasFDerivAt
  have hDJAtPath : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) (G x))
      (G x+(0:ℝ) • W x) := by
    simpa only [zero_smul,add_zero] using hDJ.hasFDerivAt
  have hJPath := hJAtPath.comp_hasDerivAt 0 hPath
  have hDJPath := hDJAtPath.comp_hasDerivAt 0 hPath
  have hEach (i : Fin n) : HasDerivAt
      (fun t : ℝ =>
        PDE.partialDeriv i gamma x*J (G x+t • W x) i +
        gamma x*(fderiv ℝ J (G x+t • W x)
          (fderiv ℝ G x (e i)+t • fderiv ℝ W x (e i))) i)
      (PDE.partialDeriv i gamma x*(fderiv ℝ J (G x) (W x)) i +
        gamma x*((fderiv ℝ (fderiv ℝ J) (G x) (W x))
          (fderiv ℝ G x (e i)) +
            fderiv ℝ J (G x) (fderiv ℝ W x (e i))) i) 0 := by
    have hHPath : HasDerivAt
        (fun t : ℝ => fderiv ℝ G x (e i)+t • fderiv ℝ W x (e i))
        (fderiv ℝ W x (e i)) 0 := by
      simpa only [Pi.add_apply,zero_add,one_smul,id_eq] using! (hasDerivAt_const 0 (fderiv ℝ G x (e i))).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ W x (e i)))
    have hJi := (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hJPath
    have hAi := (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hDJPath.clm_apply hHPath)
    simpa only [Function.comp_def,Pi.add_apply,zero_smul,add_zero,EuclideanSpace.coe_proj] using!
      (hJi.const_mul (PDE.partialDeriv i gamma x)).add (hAi.const_mul (gamma x))
  have hParameter : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n,(
        PDE.partialDeriv i gamma x*J (G x+t • W x) i +
        gamma x*(fderiv ℝ J (G x+t • W x)
          (fderiv ℝ G x (e i)+t • fderiv ℝ W x (e i))) i)) L 0 :=
    HasDerivAt.fun_sum (fun i hi => hEach i)
  have hCoefficient := hDJ.hasFDerivAt.comp x hG.hasFDerivAt
  have hApply := hCoefficient.clm_apply hW.hasFDerivAt
  have hSpatial : PDE.divergence
      (fun y => gamma y • (fderiv ℝ J (G y) (W y))) x=L := by
    apply Finset.sum_congr rfl
    intro i hi
    have hAiScalar := (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hApply
    have hProd := hgamma.hasFDerivAt.mul hAiScalar
    simp only [Function.comp_def,Pi.mul_apply,EuclideanSpace.coe_proj] at hProd
    change fderiv ℝ
      (fun y => gamma y*(fderiv ℝ J (G y) (W y)) i) x (e i)=_
    have hProductFun :
        gamma*(fun y => (fderiv ℝ J (G y) (W y)) i)=
          (fun y => gamma y*(fderiv ℝ J (G y) (W y)) i) := rfl
    rw [hProductFun] at hProd
    rw [hProd.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul]
    rw [hSymm (fderiv ℝ G x (e i)) (W x)]
    simp only [EuclideanSpace.coe_proj,PiLp.add_apply,PDE.partialDeriv,e]
    ring
  rw [hSpatial]
  exact hParameter

end WeightedCalderon.HolderBanach
end
