module
public import ActualOriginalW1pAnchoredH1Bound
public import AccessibleUnion
/-! Construct every compact regular observation room and its positive band,
then the literal anchored H1 bound on ALL original W01p states.
The SAME canonical reader retains both actual scalar and gradient readings.
No room, band, reader or norm certificate is supplied. This is the genuine
compact-window/connected-ball route; no Lipschitz-tube construction is asserted.
Codex AI reuses the accepted attributed accessibility,
anchored propagation and all-W01p density/readout parents unchanged. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "E" => Space (m+1)
local notation "e" => graphEmbeddingL D C hp hC γ a hγm hγnonneg hγC ha

theorem exists_actual_compact_anchored_H1_observation_all_original_W1p0
    (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ x ∈ D.carrier, c ≤ γ x) (hγhi : ∀ x ∈ D.carrier, γ x ≤ C)
    (hahi : ∀ x ∈ D.carrier, ‖a x‖ ≤ N)
    (K : Set E) (hK : IsCompact K)
    (hKU : K ⊆ Accessibility.exteriorAccessible D.carrier a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (V : Set E) (hV : IsOpen V),
      K ⊆ V ∧ IsCompact (closure V) ∧
      closure V ⊆ Accessibility.exteriorAccessible D.carrier a ∧
      (∀ x ∈ (D.carrier : Set E) ∩ V, δ ≤ ‖a x‖) ∧
      ∃ B : ℝ, 0 < B ∧
        ∀ U : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set E),
          let W := localH1Representative D C hp hC γ a hγm hγnonneg hγC ha V hV (e U)
          ‖W‖ ≤ B*Real.sqrt (∫ x, ‖tensorSqrt p (γ x) (a x)
            (DirichletGraph.vectorGradient U x)‖^2 ∂domainMeasure D.carrier) ∧
          (wkpBaseCoordinateCLM W : E → ℝ)
            =ᵐ[volume.restrict ((D.carrier : Set E) ∩ V)] (W1p0.fnL U : E → ℝ) ∧
          (wkpGradientCLM W : E → E)
            =ᵐ[volume.restrict ((D.carrier : Set E) ∩ V)]
              (DirichletGraph.vectorGradient U : E → E) ∧
          (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V,
            x ∉ D.carrier → wkpBaseCoordinateCLM W x = 0) := by
  obtain ⟨δ,hδ,V,hV,hKV,hVc,hVU,hwindow⟩ :=
    Accessibility.exists_compact_exterior_accessible_window D.carrier a K hK hKU
  obtain ⟨B,hB,hBound⟩ := exists_actual_anchored_H1_bound_all_original_W1p0
    D C hp hC γ a hγm hγnonneg hγC ha c N δ hc hN hδ ham hγlo hγhi hahi
      V hV hVc hVU hwindow
  exact ⟨δ,hδ,V,hV,hKV,hVc,hVU,hwindow,B,hB,hBound⟩

end WeightedCalderon.SuperquadraticSource
end
