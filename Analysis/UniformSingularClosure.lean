module

public import UniformSuperquadraticClosure
public import SingularH10Form
public import H10LowerGraph

/-! In the globally noncritical uniformly bounded case every literal H1-
zero-trace field satisfies the manuscript's singular finite-energy class.
Conversely each actual singular finite-energy zero-trace graph upgrades to
H1. The actual singular weighted completion is therefore exactly the closed
image of the coercive tensor on actual H1-zero-trace gradients.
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

include hp c C δ N hc hC hδ hN hγm ham hγlo hγhi halo hahi in
theorem uniform_H10_finite_energy (W : H¹₀((D.carrier : Set (Space (m + 1))))) :
    (∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM W.val x = 0) ∧
      Integrable (fun x => ⟪wkpGradientCLM W.val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM W.val x)⟫_ℝ) (domainMeasure D.carrier) := by
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  constructor
  · filter_upwards [halo] with x hx hax
    rw [hax, norm_zero] at hx
    exact False.elim ((not_le_of_gt hδ) hx)
  · apply (L2.integrable_inner (𝕜 := ℝ) (T (wkpGradientCLM W.val)) (T (wkpGradientCLM W.val))).congr
    filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
      (wkpGradientCLM W.val), hγlo] with x hTx hγx
    exact (congrArg₂ (fun z w : Space (m + 1) => ⟪z, w⟫_ℝ) hTx hTx).trans
      (tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le (a x) _ _)

theorem singular_weightedClosure_eq_H10_range (hp2 : p < 2) :
    SingularCompletion.weightedGradientClosure hp γ a hγm ham
      (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) =
      uniformHilbertGradientRange D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  let T := uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  let G := hilbertWeightedZeroGradient D T
  let M := uniformHilbertGradientRange D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
  let hγnonneg := hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  have hclosed : IsClosed (Set.range G) := M.isClosed
  have hgen : (LinearMap.range (SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg) :
      Set (Lp (Space (m + 1)) 2 (volume.restrict (D.carrier : Set (Space (m + 1)))))) ⊆ Set.range G := by
    rintro y ⟨V, rfl⟩
    have h0 : SingularRecovery.IsAdmissible γ a (0 : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier))
        (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1)))) :=
      (SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg).zero_mem
    obtain ⟨hv2, hz2⟩ := singular_admissible_memW12_hasZeroTrace D hp hp2 c N hc hN γ a hγm ham hγlo hahi
      0 h0 V.1 V.2
    obtain ⟨W, _, hWgrad⟩ := exists_H10_of_memW12_hasZeroTrace D hv2 hz2
    refine ⟨W, ?_⟩
    apply Lp.ext
    filter_upwards [coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
        (wkpGradientCLM W.val), SingularCompletion.coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg V,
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
    obtain ⟨V, _, hVgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le W
    obtain ⟨hcritW, hQW⟩ := uniform_H10_finite_energy D hp c C δ N hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi W
    have hcritV : ∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → DirichletGraph.vectorGradient V x = 0 := by
      filter_upwards [hcritW, hVgrad] with z hcz hVz haz
      exact hVz.trans (hcz haz)
    have hQV : Integrable (fun z => ⟪DirichletGraph.vectorGradient V z,
        fluxDerivative p (γ z) (a z) (DirichletGraph.vectorGradient V z)⟫_ℝ) (domainMeasure D.carrier) := by
      apply hQW.congr
      exact hVgrad.symm.mono (fun z hz => congrArg (fun b => ⟪b, fluxDerivative p (γ z) (a z) b⟫_ℝ) hz)
    have hV0 : SingularRecovery.IsAdmissible γ a (0 : Lp (Space (m + 1)) (ENNReal.ofReal p) (domainMeasure D.carrier)) V := by
      simpa only [SingularRecovery.IsAdmissible, zero_add, domainMeasure] using And.intro hcritV hQV
    let V0 : SingularCompletion.zeroFormSubmodule hp γ a hγm ham hγnonneg := ⟨V, hV0⟩
    have heq : SingularCompletion.zeroWeightedGradient hp γ a hγm ham hγnonneg V0 = G W := by
      apply Lp.ext
      filter_upwards [SingularCompletion.coeFn_zeroWeightedGradient hp γ a hγm ham hγnonneg V0,
        coeFn_uniformTensorSqrtLpTwo p c C δ N hp hc hC hδ hN γ a hγm ham hγlo hγhi halo hahi
          (wkpGradientCLM W.val), hVgrad] with z hVz hTz hgradz
      exact hVz.trans ((congrArg (fun b => tensorSqrt p (γ z) (a z) b) hgradz).trans hTz.symm)
    have hmem := SingularCompletion.weightedGradient_mem_closure hp γ a hγm ham hγnonneg V0
    exact hW ▸ (heq ▸ hmem)

end WeightedCalderon.WeakProblem

end
