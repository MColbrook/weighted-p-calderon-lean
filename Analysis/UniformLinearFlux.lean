module

public import UniformLinearDirichlet
public import UniformSuperquadraticClosure
public import SuperquadraticPhysicalBoundary

/-! Actual uniformly elliptic variational Dirichlet-to-Neumann map for the
manuscript's Frechet tensor. Every integral and zero-trace Euler equation
uses the literal fluxDerivative. The coefficient, lower-gradient and
upper-gradient bounds are explicit and proved to imply coercivity in
UniformTensorBounds. No nonlinear regularity theorem is imported as an
assumption disguised as a PDE-solution field.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p)
  (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
  (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (halo : ∀ᵐ x ∂domainMeasure D.carrier, δ ≤ ‖a x‖)
  (hahi : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)

include hp c C δ N hc hC hδ hN hγm ham hγlo hγhi halo hahi in
theorem uniform_flux_pair_integrable
    (b d : Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :
    Integrable (fun x => ⟪b x, fluxDerivative p (γ x) (a x) (d x)⟫_ℝ)
      (domainMeasure D.carrier) := by
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  apply (L2.integrable_inner (𝕜 := ℝ) (T b) (T d)).congr
  filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b,
    coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi d,
    hγlo] with x hbx hdx hγx
  exact (congrArg₂ (fun z w : Space (m + 1) => ⟪z, w⟫_ℝ) hbx hdx).trans
    (tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le (a x) _ _)

theorem inner_uniformTensor_eq_flux_integral
    (b d : Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :
    ⟪uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b,
      uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi d⟫_ℝ =
      ∫ x, ⟪b x, fluxDerivative p (γ x) (a x) (d x)⟫_ℝ ∂domainMeasure D.carrier := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b,
    coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi d,
    hγlo] with x hbx hdx hγx
  exact (congrArg₂ (fun z w : Space (m + 1) => ⟪z, w⟫_ℝ) hbx hdx).trans
    (tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le (a x) _ _)

def uniformLinearDN : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  coercivePhysicalLinearDN D
    (uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi)
    (Real.sqrt (uniformTensorLower p c δ N))⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr (uniformTensorLower_pos p c δ N hp hc hδ hN)))
    (fun b => uniformTensorSqrtLpTwo_coercive p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b)

theorem uniformLinearDN_symmetric (F H : BoundaryData D 2) :
    uniformLinearDN D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi F H =
      uniformLinearDN D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi H F :=
  coercivePhysicalLinearDN_symmetric _ _ _ _ _ F H

include hp c C δ N hc hC hδ hN hγm ham hγlo hγhi halo hahi in
theorem exists_unique_uniformLinear_solution (F : BoundaryData D 2) :
    ∃! U : H¹((D.carrier : Set (Space (m + 1)))),
      physicalTraceTwo D U = physicalBoundaryValueTwo D F ∧
      ∀ W : H¹₀((D.carrier : Set (Space (m + 1)))),
        (∫ x, ⟪wkpGradientCLM U x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ ∂domainMeasure D.carrier) = 0 := by
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  obtain ⟨U, hU, huniq⟩ := exists_unique_coercivePhysicalLinear_solution D T
    (Real.sqrt (uniformTensorLower p c δ N))⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr (uniformTensorLower_pos p c δ N hp hc hδ hN)))
    (fun b => uniformTensorSqrtLpTwo_coercive p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b) F
  have hid (Z : H¹((D.carrier : Set (Space (m + 1)))))
      (W : H¹₀((D.carrier : Set (Space (m + 1))))) :
      ⟪T (wkpGradientCLM Z), hilbertWeightedZeroGradient D T W⟫_ℝ =
        ∫ x, ⟪wkpGradientCLM Z x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ ∂domainMeasure D.carrier :=
    inner_uniformTensor_eq_flux_integral D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi _ _
  refine ⟨U, ⟨hU.1, fun W => (hid U W).symm.trans (hU.2 W)⟩, ?_⟩
  intro V hV
  exact huniq V ⟨hV.1, fun W => (hid V W).trans (hV.2 W)⟩

theorem uniformLinearDN_solution_formula
    (F H : BoundaryData D 2) (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (hU : physicalTraceTwo D U = physicalBoundaryValueTwo D F)
    (horth : ∀ W : H¹₀((D.carrier : Set (Space (m + 1)))),
      (∫ x, ⟪wkpGradientCLM U x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ ∂domainMeasure D.carrier) = 0)
    (hV : physicalTraceTwo D V = physicalBoundaryValueTwo D H) :
    uniformLinearDN D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi F H =
      ∫ x, ⟪wkpGradientCLM U x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM V x)⟫_ℝ ∂domainMeasure D.carrier := by
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  have horth' (W : H¹₀((D.carrier : Set (Space (m + 1))))) :
      ⟪T (wkpGradientCLM U), hilbertWeightedZeroGradient D T W⟫_ℝ = 0 := by
    change ⟪T (wkpGradientCLM U), T (wkpGradientCLM W.val)⟫_ℝ = 0
    rw [inner_uniformTensor_eq_flux_integral D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi]
    exact horth W
  change coercivePhysicalLinearDN D T _ _ _ F H = _
  rw [coercivePhysicalLinearDN_solution_formula D T _ _ _ F H U V hU horth' hV]
  exact inner_uniformTensor_eq_flux_integral D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi _ _

theorem uniformLinearDN_eq_superquadraticPhysicalBoundaryForm (hp2 : 2 < p)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier)) :
    uniformLinearDN D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi =
      superquadraticPhysicalBoundaryForm D hp2 C N hC hN.le γ a hγm
        (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi ha hahi := by
  unfold uniformLinearDN coercivePhysicalLinearDN superquadraticPhysicalBoundaryForm superquadraticPhysicalTensorLift
  rw [superquadratic_weightedClosure_eq_H10_range D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi hp2 ha]
  rw [← uniformTensor_eq_superquadraticTensor D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi hp2]
  rfl

end WeightedCalderon.WeakProblem

end
