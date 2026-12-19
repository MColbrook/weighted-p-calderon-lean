module
public import FullHolderActualScalarJetReadings
public import FullHolderNonlinearPFluxDivergence
public import FullHolderNoncriticalNeighborhood
public import ActualSpatialPFluxDivergenceFormula
/-! Literal spatial divergence from ONE given genuine scalar reading of
the actual full jet. First and second derivatives are DERIVED by local
uniqueness from its closed derivative graph. Current noncriticality is
derived from the actual normalized Banach bound. No atlas, ambient-jet,
PDE or derivative certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a p : ℝ)

theorem actual_spatial_divergence_of_true_holder_jet
    (coefficient : FullHolder1 X n r U hU a) (f : FullHolder2 X n r U hU a)
    (g0 : Fin n → HolderScalar X a) (inv0 pow0 pow1 : HolderScalar X a)
    (hPos : ∀ x : X,0<∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)
    (hInv : ∀ x : X,holderScalarValue X inv0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)⁻¹)
    (hPow0 : ∀ x : X,holderScalarValue X pow0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)^((p-2)/2))
    (hPow1 : ∀ x : X,holderScalarValue X pow1 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)^((p-2)/2-1))
    (Gamma F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : ContDiff ℝ 2 F)
    (hGammaRead : EqOn Gamma (fun y => holderScalarValue X coefficient.val.1 (r y)) U)
    (hFRead : EqOn F (fun y => holderScalarValue X f.val.1 (r y)) U)
    (hz : ‖holderNormalizedSquaredLength X n a g0 inv0 f.val.2.1‖ < 1) :
    ∀ x∈U,holderScalarValue X
      (holderPFluxDivergence X n a p g0 inv0 pow0 pow1
        ((coefficient.val.1,coefficient.val.2),(f.val.2.1,f.val.2.2))) (r x)=
      PDE.divergence (fun y => flux p (Gamma y) (gradient F y)) x := by
  have hGammaD := fullHolder1_actual_fderiv_of_scalar_reading
    X n r U hU a coefficient Gamma hGammaRead
  have hGammaPart := fullHolder1_actual_coordinate_derivative
    X n r U hU a coefficient Gamma hGammaRead
  have hJets := fullHolder2_actual_coordinate_jets X n r U hU a f F hFRead
  have hGradC : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right (m := 1) (by norm_num))
  intro x hx
  have hGradRead (i : Fin n) :
      gradient F x i=holderScalarValue X (f.val.2.1 i) (r x) :=
    (PDE.fderiv_apply_single_one_eq_gradient_apply F x i).symm.trans (hJets.1 x hx i)
  have hHessRead (i j : Fin n) : PDE.partialDeriv i (gradient F) x j=
      holderScalarValue X (f.val.2.2 j i) (r x) := by
    rw [PDE.partialDeriv_apply i j (hGradC.differentiable (by norm_num) x)]
    have hFun : (fun y => gradient F y j)=PDE.partialDeriv j F :=
      funext (fun y => (PDE.fderiv_apply_single_one_eq_gradient_apply F y j).symm)
    change fderiv ℝ (fun y => gradient F y j) x (EuclideanSpace.single i 1)=_
    rw [hFun]
    exact hJets.2 x hx j i
  have hLength := holderSquaredLength_pos_of_normalized_small
    X n a g0 inv0 f.val.2.1 hz (r x) (hPos (r x)) (hInv (r x))
  have hNonzero : gradient F x≠0 := by
    intro hzero
    have hCoords (i : Fin n) : holderScalarValue X (f.val.2.1 i) (r x)=0 :=
      (hGradRead i).symm.trans (congrArg (fun v => v i) hzero)
    simpa only [hCoords,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero,
      lt_self_iff_false] using hLength
  have hActual := actual_spatial_weighted_pflux_divergence p Gamma (gradient F) x
    (hGammaD x hx).differentiableAt (hGradC.differentiable (by norm_num) x) hNonzero
  rw [holderPFluxDivergence_value X n a p g0 inv0 pow0 pow1
    ((coefficient.val.1,coefficient.val.2),(f.val.2.1,f.val.2.2)) hz (r x)
      (hPos (r x)) (hInv (r x)) (hPow0 (r x)) (hPow1 (r x))]
  have hGammaValue : Gamma x=holderScalarValue X coefficient.val.1 (r x) := hGammaRead hx
  simpa only [hGammaValue,hGammaPart x hx,hGradRead,hHessRead,mul_assoc] using hActual.symm

end WeightedCalderon.HolderBanach
end
