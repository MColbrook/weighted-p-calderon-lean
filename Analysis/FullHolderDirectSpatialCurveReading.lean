module
public import FullHolderTrueSpatialDivergenceReading
public import FullHolderParameterCurve
/-! One true scalar parameter curve reads the actual Banach nonlinear map.
Its entire first/second spatial jet is derived from the closed jet graph;
no per-parameter ambient extension or chart/PDE certificate is used.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem holderDirichletMap_direct_actual_spatial_curve
    {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    [Nonempty (closure U)]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,(r x : EuclideanSpace ℝ (Fin n))=x)
    (a p : ℝ) (Bdry : Set (closure U))
    (coefficient : FullHolder1 (closure U) n r U hU a)
    (f0 : FullHolder2 (closure U) n r U hU a)
    (inv0 pow0 pow1 : HolderScalar (closure U) a)
    (hPos : ∀ x : closure U,0<∑ i : Fin n,(holderScalarValue _ (f0.val.2.1 i) x)^2)
    (hInv : ∀ x : closure U,holderScalarValue _ inv0 x=
      (∑ i : Fin n,(holderScalarValue _ (f0.val.2.1 i) x)^2)⁻¹)
    (hPow0 : ∀ x : closure U,holderScalarValue _ pow0 x=
      (∑ i : Fin n,(holderScalarValue _ (f0.val.2.1 i) x)^2)^((p-2)/2))
    (hPow1 : ∀ x : closure U,holderScalarValue _ pow1 x=
      (∑ i : Fin n,(holderScalarValue _ (f0.val.2.1 i) x)^2)^((p-2)/2-1))
    (gamma psi : EuclideanSpace ℝ (Fin n) → ℝ) (hpsi : ContDiff ℝ 2 psi)
    (hGammaValue : ∀ x : closure U,holderScalarValue _ coefficient.val.1 x=gamma x)
    (hPsiValue : ∀ x : closure U,holderScalarValue _ f0.val.1 x=psi x)
    (v : fullHolder2ZeroBoundary (closure U) n r U hU a Bdry)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (hH : ContDiff ℝ 2 H)
    (hHValue : ∀ x : closure U,H x=holderScalarValue _ v.val.val.1 x) :
    ∀ᶠ t : ℝ in 𝓝 0,∀ x∈U,
      holderScalarValue (closure U)
        (holderNonlinearDirichletMap (closure U) n r U hU a Bdry
          p f0 inv0 pow0 pow1 (coefficient,t • v)) (r x)=
        PDE.divergence (fun y => flux p (gamma y)
          (gradient psi y+t • gradient H y)) x := by
  filter_upwards [holderFull2ParameterCurve_eventually_small
    (closure U) n r U hU a Bdry f0 inv0 v] with t ht
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun y => psi y+t*H y
  have hP : ContDiff ℝ 2 P := by
    simpa only [P,smul_eq_mul] using! hpsi.add (hH.const_smul t)
  have hCoefficientRead : EqOn gamma
      (fun y => holderScalarValue (closure U) coefficient.val.1 (r y)) U := by
    intro y hy
    have h := hGammaValue (r y)
    rw [hR y hy] at h
    exact h.symm
  have hCurrentRead : EqOn P
      (fun y => holderScalarValue (closure U)
        (holderFull2ParameterCurve (closure U) n r U hU a Bdry f0 v t).val.1 (r y)) U := by
    intro y hy
    change psi y+t*H y=holderScalarValue (closure U)
      (holderFull2ParameterCurve (closure U) n r U hU a Bdry f0 v t).val.1 (r y)
    rw [holderFull2ParameterCurve_value,hPsiValue,←hHValue (r y),hR y hy]
  have hReading := actual_spatial_divergence_of_true_holder_jet
    (closure U) n r U hU a p coefficient
    (holderFull2ParameterCurve (closure U) n r U hU a Bdry f0 v t)
    f0.val.2.1 inv0 pow0 pow1 hPos hInv hPow0 hPow1 gamma P hP
    hCoefficientRead hCurrentRead ht
  have hGradientAdd : gradient P=(fun y => gradient psi y+t • gradient H y) := by
    funext y
    have hSum : HasFDerivAt P (fderiv ℝ psi y+t • fderiv ℝ H y) y := by
      simpa only [P,smul_eq_mul] using!
        (hpsi.differentiable (by norm_num) y).hasFDerivAt.add
          ((hH.differentiable (by norm_num) y).hasFDerivAt.const_smul t)
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ P y)=_
    rw [hSum.fderiv]
    simp only [gradient,map_add,map_smul]
  intro x hx
  have hMap := congrArg (fun Q : HolderScalar (closure U) a =>
      holderScalarValue (closure U) Q (r x))
    (holderNonlinearDirichletMap_apply_parameter_curve
      (closure U) n r U hU a Bdry p f0 inv0 pow0 pow1 coefficient v t)
  have hToP := hMap.trans (hReading x hx)
  simpa only [hGradientAdd] using hToP

end WeightedCalderon.HolderBanach
end
