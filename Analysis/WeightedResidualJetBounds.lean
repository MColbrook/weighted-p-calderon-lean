module

public import WeightedProjectedResidual
public import UniformHarmonicDistributionJets
public import PDE.FDeriv.PartialDeriv.Norm

/-! DERIVED source-uniform classical word bounds of the ACTUAL projected harmonic residual. All finite-order/H1/interior jets constants are constructed before the source. Literal forcing, geometry and genuine smooth reading remain explicit; the metric specialization discharges the forcing separately. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_weightedProjectedResidual_local_word_uniform_bound
    (Ω O : Opens E) (hOΩ : O ≤ Ω)
    (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (hOK : (O : Set E) ⊆ (K : Set E))
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (U : Set E) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Compacts E) (hLU : (L : Set E) ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ V)
    (W : Set E) (hW : IsOpen W) (hOW : (O : Set E) ⊆ W)
    (hχW : ∀ x ∈ W, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E))
    (hposO : ∀ x ∈ (O : Set E), Matrix.PosDef (fun i j => a i j x))
    (S Z : Opens E) (hΩS : Ω ≤ S) (T : 𝓓'(nativeProductDomain S Z,ℝ))
    (H : Compacts E) (hHZ : (H : Set E) ⊆ (Z : Set E))
    (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ (Z : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E))
    (b : List (Fin n)) (x : E) (hx : x ∈ (O : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓓_{H}(E,ℝ)),
        (∀ ψ : 𝓓(Ω,ℝ), restrictedMultipliedTensorProjection hn S Z Ω T w hw
          (TestFunction.ofSupportedIn hHZ f) (matrixTestOperator a ha Ω ψ) =
          ∫ y, (f y*ρ y)*ψ y ∂volume.restrict (Ω : Set E)) →
        ∀ (v : E → ℝ), ContDiffOn ℝ ∞ v (O : Set E) →
          (weightedProjectedResidual Ω hn hΩb A hA S Z T H hHZ ρ hρ w hw f).comp
            (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
            Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ →
          ‖PDE.iteratedPartialDeriv b v x‖ ≤
            C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ H)) f) := by
  have hLΩ : (L : Set E) ⊆ (Ω : Set E) :=
    hLU.trans ((subset_closure.trans hUV).trans (subset_closure.trans hVΩ))
  obtain ⟨r,D,hD,hbound⟩ := exists_uniform_weightedProjectedResidual_finite_order_bound
    Ω hn hΩb A hA S Z hΩS T L hLΩ H hHZ ρ hρ w hw
  obtain ⟨C,hC,hjet⟩ := exists_harmonic_distribution_local_jet_uniform_finite_order_bound
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus
    r b.length {x} isCompact_singleton (singleton_subset_iff.mpr hx) hposO
  refine ⟨r,D*C,mul_nonneg hD hC,?_⟩
  intro f hforce v hv hrep
  let N := (((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ H)) f)
  have hN : 0 ≤ N := apply_nonneg _ _
  have hH := weightedProjectedResidual_harmonic Ω hn hΩb A hA a ha hs hArep
    S Z T H hHZ ρ hρ w hw f hforce
  have hvx : ContDiffAt ℝ b.length v x :=
    (hv.contDiffAt (O.isOpen.mem_nhds hx)).of_le (by simp)
  calc
    _ ≤ ‖iteratedFDeriv ℝ b.length v x‖ :=
      PDE.norm_iteratedPartialDeriv_le_norm_iteratedFDeriv b hvx
    _ ≤ (D*N)*C := hjet _ (D*N) (mul_nonneg hD hN) (hbound f) hH v hv hrep x (mem_singleton x)
    _ = _ := by ring

end WeightedCalderon.DistributionRegularity
end
