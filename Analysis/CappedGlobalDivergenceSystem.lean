module

public import CappedGlobalH2
public import CappedWeightedLinearization
public import NativeL2Linearization
public import CriticalSobolevHessian

/-!
# Actual physical capped gradient system with only a scalar L2 divergence load

The given original H1 affine state acquires a genuine global H2 graph from
actual interior/boundary pieces. True unweighting constructs f=J(DU).Db in
L2. The actual bounded symmetric elliptic Jacobian classes are constructed,
and genuine weak H2 flux differentiation yields the EVERY-H10 component
equation with RHS -<f,D_k test>. No derivative/H1 source, Hessian of b,
coefficient, weak equation, H2 or gradient C0 certificate is supplied.
These are physical-coordinate equations, not an autonomous nonlinear
halfspace claim after a curved chart. Constants retain fixed-cap dependence.
Author: Codex AI. Reuse: attributed actual source H2,
PDEAtlas coefficient construction and NativeL2Linearization by Codex AI
Codex AI, with the original analytic author's weak-flux tools.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 theorem capped_jacobian_symmetric {n : ℕ} (p ε L : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix (cappedRegularizedFlux p 1 ε L) g i j=
      jacobianMatrix (cappedRegularizedFlux p 1 ε L) g j i := by
  have hd := hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL g
  rw [jacobianMatrix_apply_eq_fderiv hd.differentiableAt,hd.fderiv,
    jacobianMatrix_apply_eq_fderiv hd.differentiableAt,hd.fderiv]
  have hs : ⟪cappedRegularizedTensor p 1 ε L g (EuclideanSpace.single j 1),EuclideanSpace.single i 1⟫_ℝ=
      ⟪cappedRegularizedTensor p 1 ε L g (EuclideanSpace.single i 1),EuclideanSpace.single j 1⟫_ℝ := by
    rw [cappedRegularizedTensor_symmetric]
    exact real_inner_comm _ _
  simpa only [EuclideanSpace.inner_single_right,conj_trivial,mul_one,one_mul] using hs

 theorem exists_weighted_capped_global_divergence_system {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω)
    (hE : ∀ a,ContDiff ℝ 2 (fun x => A.chart a x))
    (hEi : ∀ a,ContDiff ℝ 2 (fun y => (A.chart a).symm y))
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (G U : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] f0)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (hweak : ∀ v : Wkp0SpaceOn n 1 2 Ω,
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x ∂domainMeasure n Ω)=0) :
    ∃ (W : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω) (B : Fin n → Fin n → DerivLp n ∞ Ω),
      lowerOrderCLM (by omega : 1 ≤ 2) W=U ∧
      ((f : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => ⟪cappedRegularizedFlux p 1 ε L (wkpGradientCLM U x),gradient b x⟫_ℝ) ∧
      (∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => jacobianMatrix (cappedRegularizedFlux p 1 ε L) (wkpGradientCLM U x) i j) ∧
      (∀ i j,‖B i j‖≤(cappedUpperConstant p 1 ε L).toNNReal) ∧
      AEUniformlyElliptic B (cappedLowerConstant p 1 ε L) ∧
      (∀ᵐ x ∂domainMeasure n Ω,∀ i j,B i j x=B j i x) ∧
      ∀ (k : Fin n) (v : H10SpaceOn n Ω),
        interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) v=
          -⟪f,derivCoordCLM k v⟫_ℝ := by
  obtain ⟨W,hW⟩ := exists_weighted_capped_global_H2 A hE hEi p ε L hp hε hL b hb hbc f0 hf0 G U hG htrace hweak
  let J := (cappedRegularizedFlux p 1 ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hJ : ContDiff ℝ 1 J := (cappedRegularizedFlux_contDiff p 1 ε L hε hL).of_le (by simp)
  have hLip := cappedRegularizedFlux_lipschitz (E := EuclideanSpace ℝ (Fin n)) p 1 ε L hp (by norm_num) hε hL
  obtain ⟨f,hf,heq⟩ := exists_unweighted_capped_equation p ε L hp hε hL b hb hbc U hweak
  obtain ⟨q,hq,hpair⟩ := exists_L2_flux_pairing_of_lipschitz A.bounded hLip U
  have hweakq (v : Wkp0SpaceOn n 1 2 Ω) :
      (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ := by
    rw [← (hpair v).2,(heq v).2,L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [baseCoordCLM_apply,wkpBaseCoordinateCLM_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  have hD : ContDiff ℝ 2 (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (cappedEnergyDensity_contDiff p 1 ε L hε hL).of_le (by simp)
  have hθ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  obtain ⟨B,hBrep,hBbound,hB⟩ :=
    PDE.Elliptic.Regularity.Quasilinear.exists_measurable_linearizedCoefficients_of_gradientDensity
      hD (cappedEnergyDensity_hessian_norm_le p 1 ε L hp (by norm_num) hε hL) hθ
      (fun z ξ => (cappedEnergyHessian_global_bounds p 1 ε L hp (by norm_num) hε hL z ξ).1)
      (Lp.aestronglyMeasurable (wkpGradientCLM U))
  have hDJ : gradient (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ)=J :=
    funext (gradient_cappedEnergyDensity p 1 ε L hε hL)
  simp only [hDJ] at hBrep
  have hsym : ∀ᵐ x ∂domainMeasure n Ω,∀ i j,B i j x=B j i x := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hBrep i))] with x hx
    intro i j
    rw [hx i j,hx j i]
    exact capped_jacobian_symmetric p ε L hε hL (wkpGradientCLM U x) i j
  refine ⟨W,f,B,hW,hf,hBrep,hBbound,hB,hsym,?_⟩
  intro k v
  apply WeightedCalderon.Extension.native_H2_L2_linearized_divergence_equation A.isOpen hJ hLip
    (by simp [J,cappedRegularizedFlux]) W q
  · simpa only [hW] using hq
  · exact hweakq
  · intro i j
    simpa only [hW] using hBrep i j

end WeightedCalderon.CriticalRegularity
