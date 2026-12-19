module
public import FullHolderClosedDomainC2Reading
public import FullHolderNonlinearDirichletMap
public import FullHolderNoncriticalNeighborhood
public import ActualSpatialPFluxDivergenceFormula
/-! The full-Holder nonlinear jet formula is the LITERAL spatial
divergence of the actual weighted p-flux. The ambient C1 coefficient /
C2 scalar representatives and all closed-domain derivatives are constructed
from the genuine jets. Perturbed noncriticality is derived from the
normalized Banach norm bound. Codex AI; real jet extension / calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology Gradient
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000

theorem exists_actual_spatial_reading_of_holder_divergence
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U] [Nonempty (closure U)]
    (hChart : ∀ i,ContDiff ℝ 2 (hU.chart i))
    (hInvChart : ∀ i,ContDiff ℝ 2 (hU.chart i).symm)
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a p : ℝ)
    (gamma : FullHolder1 (closure U) n r U hU.isOpen a)
    (f : FullHolder2 (closure U) n r U hU.isOpen a)
    (g0 : Fin n → HolderScalar (closure U) a)
    (inv0 pow0 pow1 : HolderScalar (closure U) a)
    (hPos : ∀ x : closure U,0<∑ i : Fin n,(holderScalarValue (closure U) (g0 i) x)^2)
    (hInv : ∀ x : closure U,holderScalarValue (closure U) inv0 x=
      (∑ i : Fin n,(holderScalarValue (closure U) (g0 i) x)^2)⁻¹)
    (hPow0 : ∀ x : closure U,holderScalarValue (closure U) pow0 x=
      (∑ i : Fin n,(holderScalarValue (closure U) (g0 i) x)^2)^((p-2)/2))
    (hPow1 : ∀ x : closure U,holderScalarValue (closure U) pow1 x=
      (∑ i : Fin n,(holderScalarValue (closure U) (g0 i) x)^2)^((p-2)/2-1))
    (hz : ‖holderNormalizedSquaredLength (closure U) n a g0 inv0 f.val.2.1‖ < 1) :
    ∃ Gamma F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 Gamma ∧ HasCompactSupport Gamma ∧
      ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      (∀ x : closure U,Gamma x=holderScalarValue (closure U) gamma.val.1 x) ∧
      (∀ x : closure U,F x=holderScalarValue (closure U) f.val.1 x) ∧
      (∀ (x : closure U) (i : Fin n),
        gradient F x i=holderScalarValue (closure U) (f.val.2.1 i) x) ∧
      (∀ x : closure U,
        holderScalarValue (closure U)
          (holderPFluxDivergence (closure U) n a p g0 inv0 pow0 pow1
            ((gamma.val.1,gamma.val.2),(f.val.2.1,f.val.2.2))) x =
          PDE.divergence (fun y => flux p (Gamma y) (gradient F y)) x) := by
  obtain ⟨Gamma,hGamma,hGammac,hGammaRead,hGammaD⟩ :=
    fullHolder1_exists_actual_compact_C1_scalar r hR a gamma
  obtain ⟨F,hF,hFc,hFRead,hFDRead,hFDDRead⟩ :=
    fullHolder2_exists_actual_compact_C2_scalar hChart hInvChart r hR a f
  have hGradC : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.contDiff.comp
        (hF.fderiv_right (m := 1) (by norm_num))
  have hGradRead (x : closure U) (i : Fin n) :
      gradient F x i=holderScalarValue (closure U) (f.val.2.1 i) x := by
    rw [←PDE.fderiv_apply_single_one_eq_gradient_apply,hFDRead x,
      coordinateDifferential_apply_single]
  have hGammaPart (x : closure U) (i : Fin n) :
      PDE.partialDeriv i Gamma x=holderScalarValue (closure U) (gamma.val.2 i) x := by
    change fderiv ℝ Gamma x (EuclideanSpace.single i 1)=_
    rw [hGammaD x,coordinateDifferential_apply_single]
  have hHessRead (x : closure U) (i j : Fin n) :
      PDE.partialDeriv i (gradient F) x j=
        holderScalarValue (closure U) (f.val.2.2 j i) x := by
    rw [PDE.partialDeriv_apply i j (hGradC.differentiable (by norm_num) x)]
    have hFun : (fun y => gradient F y j)=
        (fun y => fderiv ℝ F y (EuclideanSpace.single j 1)) :=
      funext (fun y => (PDE.fderiv_apply_single_one_eq_gradient_apply F y j).symm)
    change fderiv ℝ (fun y => gradient F y j) x (EuclideanSpace.single i 1)=_
    rw [hFun,hFDDRead x j,coordinateDifferential_apply_single]
  refine ⟨Gamma,F,hGamma,hGammac,hF,hFc,hGammaRead,hFRead,hGradRead,?_⟩
  intro x
  have hLength := holderSquaredLength_pos_of_normalized_small
    (closure U) n a g0 inv0 f.val.2.1 hz x (hPos x) (hInv x)
  have hNonzero : gradient F x≠0 := by
    intro hzero
    have hCoords (i : Fin n) :
        holderScalarValue (closure U) (f.val.2.1 i) x=0 :=
      (hGradRead x i).symm.trans (congrArg (fun v => v i) hzero)
    simpa only [hCoords,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero,
      lt_self_iff_false] using hLength
  have hActual := actual_spatial_weighted_pflux_divergence p Gamma (gradient F) x
    (hGamma.differentiable (by norm_num) x)
    (hGradC.differentiable (by norm_num) x) hNonzero
  rw [holderPFluxDivergence_value (closure U) n a p g0 inv0 pow0 pow1
    ((gamma.val.1,gamma.val.2),(f.val.2.1,f.val.2.2)) hz x
      (hPos x) (hInv x) (hPow0 x) (hPow1 x)]
  simpa only [hGammaRead,hGammaPart,hGradRead,hHessRead,mul_assoc] using hActual.symm

end WeightedCalderon.HolderBanach
end
