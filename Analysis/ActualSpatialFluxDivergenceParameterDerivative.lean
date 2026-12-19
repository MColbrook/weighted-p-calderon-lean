module
public import ActualFluxDivergenceJetLinearization
/-! The LITERAL spatial divergence of a smooth flux has the genuine
parameter derivative div(gamma DJ(G) W). Only C1 spatial fields are
used. This proves the parameter/spatial interchange through the actual
second Frechet derivative, without assuming a differentiated PDE.
Codex AI; Mathlib chain/product and Schwarz calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_parameter_derivative_of_spatial_flux_divergence {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ 2 J)
    (gamma : EuclideanSpace ℝ (Fin n) → ℝ)
    (G W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hgamma : DifferentiableAt ℝ gamma x)
    (hG : DifferentiableAt ℝ G x) (hW : DifferentiableAt ℝ W x) :
    HasDerivAt
      (fun t : ℝ => PDE.divergence
        (fun y => gamma y • J (G y+t • W y)) x)
      (PDE.divergence (fun y => gamma y • (fderiv ℝ J (G y) (W y))) x) 0 := by
  classical
  have hWhole (t : ℝ) : PDE.divergence
      (fun y => gamma y • J (G y+t • W y)) x =
      ∑ i : Fin n,(
        PDE.partialDeriv i gamma x*J (G x+t • W x) i +
        gamma x*(fderiv ℝ J (G x+t • W x)
          (fderiv ℝ G x (EuclideanSpace.single i 1)+
            t • fderiv ℝ W x (EuclideanSpace.single i 1))) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hV := hG.hasFDerivAt.add (hW.hasFDerivAt.const_smul t)
    have hJC := (hJ.differentiable (by norm_num) (G x+t • W x)).hasFDerivAt.comp x hV
    have hCoordinate := (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hJC
    have hProd := hgamma.hasFDerivAt.mul hCoordinate
    simp only [Function.comp_def,EuclideanSpace.coe_proj,Pi.add_def,Pi.smul_def] at hProd
    have hProductFun : gamma*(fun y => J (G y+t • W y) i)=
        (fun y => gamma y*J (G y+t • W y) i) := rfl
    rw [hProductFun] at hProd
    change fderiv ℝ (fun y => gamma y*J (G y+t • W y) i) x
      (EuclideanSpace.single i 1)=_
    rw [hProd.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,EuclideanSpace.coe_proj,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PDE.partialDeriv]
    ring
  have hFun :
      (fun t : ℝ => PDE.divergence (fun y => gamma y • J (G y+t • W y)) x) =
      (fun t : ℝ => ∑ i : Fin n,(
        PDE.partialDeriv i gamma x*J (G x+t • W x) i +
        gamma x*(fderiv ℝ J (G x+t • W x)
          (fderiv ℝ G x (EuclideanSpace.single i 1)+
            t • fderiv ℝ W x (EuclideanSpace.single i 1))) i)) := funext hWhole
  rw [hFun]
  exact actual_flux_divergence_jet_parameter_derivative
    J gamma G W x hJ.contDiffAt hgamma hG hW

end WeightedCalderon.HolderBanach
end
