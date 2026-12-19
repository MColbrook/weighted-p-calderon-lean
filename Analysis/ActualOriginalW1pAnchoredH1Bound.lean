module
public import ActualWeightedClosureW1pLocalReading
public import SuperquadraticUnionH1
/-! Literal weighted H1 restriction bound on ALL original W01p data, with
SAME weighted energy and actual scalar/gradient readings of the zero extension.
The uniform local H1 operator is constructed from anchored test estimates.
This closes the density/readout step; it does not assert the separate first
two-term Poincare inequality for every connected Lipschitz tube.
Codex AI; attributed weighted-completion parents reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1≤ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2<p) (hC : 0≤C)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x∂domainMeasure D.carrier,0≤γ x)
    (hγC : ∀ᵐ x∂domainMeasure D.carrier,γ x≤C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "E" => Space (m+1)
local notation "e" => graphEmbeddingL D C hp hC γ a hγm hγnonneg hγC ha

theorem actual_original_W1p0_weighted_graph_norm_sq
    (U : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set E)) :
    ‖e U‖^2=∫ x,‖tensorSqrt p (γ x) (a x) (DirichletGraph.vectorGradient U x)‖^2
      ∂domainMeasure D.carrier := by
  have hField : ((e U).val : E→E)=ᵐ[domainMeasure D.carrier]
      (fun x=>tensorSqrt p (γ x) (a x) (DirichletGraph.vectorGradient U x)) := by
    exact coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha (DirichletGraph.vectorGradient U)
  rw [←real_inner_self_eq_norm_sq]
  change ⟪(e U).val,(e U).val⟫_ℝ=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hField] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem exists_actual_anchored_H1_bound_all_original_W1p0
    (c N δ : ℝ) (hc : 0<c) (hN : 0<N) (hδ : 0<δ)
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀x∈D.carrier,c≤γ x) (hγhi : ∀x∈D.carrier,γ x≤C)
    (hahi : ∀x∈D.carrier,‖a x‖≤N)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVU : closure V ⊆ Accessibility.exteriorAccessible D.carrier a)
    (hwindow : ∀x∈(D.carrier : Set E)∩V,δ≤‖a x‖) :
    ∃ B : ℝ,0<B ∧ ∀ U : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set E),
      let W := localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV (e U)
      ‖W‖ ≤ B*Real.sqrt (∫ x,‖tensorSqrt p (γ x) (a x) (DirichletGraph.vectorGradient U x)‖^2
        ∂domainMeasure D.carrier) ∧
      (wkpBaseCoordinateCLM W : E→ℝ)=ᵐ[volume.restrict ((D.carrier : Set E)∩V)](W1p0.fnL U : E→ℝ) ∧
      (wkpGradientCLM W : E→E)=ᵐ[volume.restrict ((D.carrier : Set E)∩V)](DirichletGraph.vectorGradient U : E→E) ∧
      (∀ᵐ x∂SobolevSpace.domainMeasure (m+1) V,x∉D.carrier → wkpBaseCoordinateCLM W x=0) := by
  obtain ⟨B,hB,hBound⟩ := exists_union_localH1Representative_norm_bound
    D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      V hV hVc hVU hwindow
  have hTest := union_localH1Representative_on_test
    D c C N δ hp hc hC hN hδ γ a hγm ham hγnonneg hγC ha hγlo hγhi hahi
      V hV hVc hVU hwindow
  refine ⟨B,hB,fun U=>?_⟩
  refine ⟨?_,actual_weighted_H1_reader_on_all_original_W1p0
    D C hp hC γ a hγm hγnonneg hγC ha V hV
      (localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV) hTest U⟩
  rw [←actual_original_W1p0_weighted_graph_norm_sq D C hp hC γ a hγm hγnonneg hγC ha U,
    Real.sqrt_sq (norm_nonneg (e U))]
  exact hBound (e U)

end WeightedCalderon.SuperquadraticSource
end
