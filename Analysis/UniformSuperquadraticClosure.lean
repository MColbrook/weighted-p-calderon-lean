module

public import HilbertGradientRange
public import UniformTensorBounds
public import HilbertZeroWeightedClosure
public import LowerExponentTrace

/-! In the globally noncritical uniformly bounded case, the manuscript's
superquadratic weighted completion is exactly the image of the actual H1-
zero-trace gradients. One inclusion uses genuine smooth H1 density; the
other uses the actual lower-exponent zero-trace bridge and the proved
closed range of the coercive tensor-gradient map. No range equality or
uniformly elliptic Dirichlet theorem is assumed.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev Topology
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

def uniformHilbertGradientRange : ClosedSubmodule ℝ (Lp (Space (m + 1)) 2 (domainMeasure D.carrier)) :=
  hilbertWeightedGradientRange D
    (uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi)
    (Real.sqrt (uniformTensorLower p c δ N))⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr (uniformTensorLower_pos p c δ N hp hc hδ hN)))
    (fun b => uniformTensorSqrtLpTwo_coercive p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b)

theorem uniformTensor_eq_superquadraticTensor (hp2 : 2 < p) :
    uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi =
      superquadraticTensorSqrtLpTwo p C N hp2.le hC hN.le γ a hγm ham
        (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi hahi := by
  apply ContinuousLinearMap.ext
  intro b
  apply Lp.ext
  filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi b,
    coeFn_superquadraticTensorSqrtLpTwo D hp2.le C N hC hN.le γ a hγm ham
      (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi hahi b] with x hux hsx
  exact hux.trans hsx.symm

include ham in
theorem superquadratic_weightedClosure_eq_H10_range (hp2 : 2 < p)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier)) :
    WeightedCompletion.weightedGradientClosure C hp2 hC γ a hγm
      (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) hγhi ha =
      uniformHilbertGradientRange D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  let G := hilbertWeightedZeroGradient D T
  let M := uniformHilbertGradientRange D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  have hclosed : IsClosed (Set.range G) := M.isClosed
  have hgen : (LinearMap.range (WeightedCompletion.zeroWeightedGradient C hp2 hC γ a hγm hγnonneg hγhi ha) :
      Set (Lp (Space (m + 1)) 2 (volume.restrict (D.carrier : Set (Space (m + 1)))))) ⊆ Set.range G := by
    rintro y ⟨V, rfl⟩
    obtain ⟨hv2, hz2⟩ := memW1p_hasZeroTrace_lowerExponent
      (ENNReal.ofReal_le_ofReal hp2.le) (graph_memW1p (Ω := D.carrier) hp V) (graph_hasZeroTrace (Ω := D.carrier) hp V)
    obtain ⟨W, _, hWgrad⟩ := exists_H10_of_memW12_hasZeroTrace D hv2 hz2
    refine ⟨W, ?_⟩
    apply Lp.ext
    filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
        (wkpGradientCLM W.val),
      coeFn_tensorSqrtLp C hp2 hC γ a hγm hγnonneg hγhi ha (DirichletGraph.vectorGradient V),
      hWgrad] with x hTx hVx hgradx
    exact hTx.trans ((congrArg (fun z => tensorSqrt p (γ x) (a x) z) hgradx).trans hVx.symm)
  apply ClosedSubmodule.ext
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact closure_minimal hgen hclosed hx
  · intro hx
    change x ∈ LinearMap.range G.toLinearMap at hx
    obtain ⟨W, hW⟩ := hx
    have hmem := superquadratic_H10_weightedGradient_mem_closure D hp2 C N hC hN.le γ a hγm hγnonneg hγhi ha hahi W
    have hT := uniformTensor_eq_superquadraticTensor D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi hp2
    have hfield : G W = superquadraticTensorSqrtLpTwo p C N hp2.le hC hN.le γ a hγm ham hγnonneg hγhi hahi
        (wkpGradientCLM W.val) := congrArg (fun L => L (wkpGradientCLM W.val)) hT
    exact hW ▸ (hfield.symm ▸ hmem)

end WeightedCalderon.WeakProblem

end
