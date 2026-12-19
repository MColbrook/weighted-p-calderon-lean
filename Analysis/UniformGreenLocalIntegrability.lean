module

public import UniformGreenWeightedIntegrability

/-! True local L1 integrability across the pole of the actual local
Dirichlet Green candidate, with one smooth inverse majorant before all
poles for every compact source region. The cutoff/Fatou bound supplies
it; no L2 pole row or desired point-source law is assumed. Includes
all real p>1 and dimension two.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "G" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenKernel_compact_column_bound
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (Space (m+1)))) :
    ∃ g : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set (Space (m+1))) ∧
      ∀ q ∈ Ω, Integrable (fun y => G (q,y)) (SobolevSpace.domainMeasure (m+1) K) ∧
        (∫ y, G (q,y) ∂SobolevSpace.domainMeasure (m+1) K) ≤ g q := by
  letI : IsFiniteMeasure (domainMeasure Ω) := ⟨by
    change volume.restrict (Ω : Set (Space (m+1))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top⟩
  obtain ⟨χ,V,hχ,hχc,hχΩ,hV,hKV,hVΩ,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K Ω hK Ω.isOpen hKΩ
  have hmem : MemLp χ 2 (domainMeasure Ω) := hχ.continuous.memLp_of_hasCompactSupport hχc
  let Fχ := hmem.toLp χ
  obtain ⟨g,hg,_hgrep,hbound⟩ := uniformGreenKernel_weighted_integrable (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi χ hχ hχc hχΩ (fun y => (hχrange y).1) Fχ hmem.coeFn_toLp
  refine ⟨g,hg,fun q hq => ?_⟩
  obtain ⟨hi,hb⟩ := hbound q hq
  have hμ : (domainMeasure Ω).restrict K = SobolevSpace.domainMeasure (m+1) K := by
    rw [domainMeasure,Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hKΩ]
  have hiK : Integrable (fun y => G (q,y) * χ y) (SobolevSpace.domainMeasure (m+1) K) := by
    have h := hi.integrableOn (s := K)
    change Integrable (fun y => G (q,y) * χ y) ((domainMeasure Ω).restrict K) at h
    rw [hμ] at h
    exact h
  have heq : (fun y => G (q,y) * χ y) =ᵐ[SobolevSpace.domainMeasure (m+1) K] fun y => G (q,y) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [hχone (hKV hy),mul_one]
  refine ⟨hiK.congr heq,?_⟩
  calc
    _ = ∫ y, G (q,y) * χ y ∂SobolevSpace.domainMeasure (m+1) K := (integral_congr_ae heq).symm
    _ ≤ ∫ y, G (q,y) * χ y ∂domainMeasure Ω := by
      rw [← hμ]
      apply setIntegral_le_integral hi
      exact Eventually.of_forall fun y => mul_nonneg
        (uniformGreenKernel_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi (q,y))
        (hχrange y).1
    _ ≤ _ := hb

 theorem uniformGreenKernel_integrable_on_compact
    (q : Space (m+1)) (hq : q ∈ Ω)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (Space (m+1)))) :
    Integrable (fun y => G (q,y)) (SobolevSpace.domainMeasure (m+1) K) := by
  obtain ⟨g,hg,hbound⟩ := uniformGreenKernel_compact_column_bound (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi K hK hKΩ
  exact (hbound q hq).1

end WeightedCalderon.GreenSource
end
