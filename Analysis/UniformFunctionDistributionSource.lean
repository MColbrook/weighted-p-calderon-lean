module

public import SupportedTestSobolev
public import SupportedCLMOrderBound
public import UniformDistributionCutoffError

/-! True uniform finite-order budgets for native function distributions of an actual compact-stage to L2 CLM. Every source/observation seminorm bound comes from actual continuity and the real L2 pairing. Codex AI; Mathlib real L2 and native distribution calculus reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace.GraphSpace
open scoped ContDiff Distributions Sobolev InnerProductSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem supportedTest_order_seminorm_mono
    (K : Compacts E) {s r : ℕ} (hs : s ≤ r) (φ : 𝓓_{K}(E,ℝ)) :
    (((Finset.Iic s).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) ≤
      (((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) := by
  have h : (Finset.Iic s).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ≤
      (Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) := by
    apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
      (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans hs))
  exact h φ

theorem exists_uniform_function_distribution_source_finite_order_bound
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    (K : Compacts E) (hKΩ : (K : Set E) ⊆ (Ω : Set E)) (L : Compacts E)
    (B : 𝓓_{L}(E,ℝ) →L[ℝ] DerivLp n 2 (Ω : Set E)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓓_{L}(E,ℝ),
      nativeFiniteOrderBound Ω K hKΩ r
        (Distribution.ofFun Ω (B f : E → ℝ) (volume.restrict (Ω : Set E)) ⊤)
        (C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f)) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure n (Ω : Set E)) :=
    SobolevSpace.isFiniteMeasure_domainMeasure_of_isBounded hΩb
  let J := supportedTestDerivativeLpCLM (Ω : Set E) K []
  obtain ⟨s,D,hD,hB⟩ := exists_supported_CLM_order_seminorm_bound L B
  obtain ⟨t,C,hC,hJ⟩ := exists_supported_CLM_order_seminorm_bound K J
  let r := max s t
  refine ⟨r,D*C,mul_nonneg hD hC,?_⟩
  intro f φ M hM hφ
  have hobs : (((Finset.Iic t).sup
      (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) φ) ≤ M := by
    apply Seminorm.finset_sup_apply_le hM
    intro i hi
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hM i φ).2
    intro x hx
    exact hφ i ((Finset.mem_Iic.mp hi).trans (le_max_right s t)) x hx
  have hsource : ‖B f‖ ≤ D*(((Finset.Iic r).sup
      (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f) :=
    (hB f).trans (mul_le_mul_of_nonneg_left
      (supportedTest_order_seminorm_mono L (le_max_left s t) f) hD)
  have hob : ‖J φ‖ ≤ C*M := (hJ φ).trans (mul_le_mul_of_nonneg_left hobs hC)
  have hloc : LocallyIntegrableOn (B f : E → ℝ) (Ω : Set E)
      (volume.restrict (Ω : Set E)) :=
    ((Lp.memLp (B f)).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have he : (Distribution.ofFun Ω (B f : E → ℝ)
      (volume.restrict (Ω : Set E)) ⊤) (TestFunction.ofSupportedIn hKΩ φ) =
      ⟪B f,J φ⟫_ℝ := by
    rw [Distribution.ofFun_apply hloc,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [supportedTestDerivativeLpCLM_ae (Ω : Set E) K [] φ] with x hx
    have heq : J φ x = φ x := by simpa only [J,PDE.iteratedPartialDeriv] using hx
    change φ x * B f x = _
    simp only [RCLike.inner_apply,conj_trivial,heq]
  rw [he]
  calc
    _ ≤ ‖B f‖*‖J φ‖ := norm_inner_le_norm _ _
    _ ≤ (D*(((Finset.Iic r).sup
        (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f))*(C*M) :=
      mul_le_mul hsource hob (norm_nonneg _) (mul_nonneg hD (apply_nonneg _ _))
    _ = _ := by ring

end WeightedCalderon.DistributionRegularity
end
