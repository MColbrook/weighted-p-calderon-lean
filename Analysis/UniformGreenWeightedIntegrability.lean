module

public import UniformGreenCandidate
public import UniformSourceMonotonicity
public import EuclideanPoleCutoffs
public import NonnegativeIntegralLimit

/-! True near-pole weighted L1 integrability of the actual local
Dirichlet kernel. Genuine smooth pole cutoffs, the full compact off-pole
source representation, the proved weak maximum principle/order comparison,
and kernel-checked Fatou prove the result. The smooth majorant is the
actual inverse of the specified envelope source, chosen before all poles.
There is no L2 row assumption across the pole and no native inverse
regularity certificate. Every real p>1 and dimension two are retained.
The strategy follows the attributed OpenAICalderon GreenColumnIntegrability;
all actual Euclidean/Sobolev bridges here are new AI proofs.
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
local notation "S" => uniformDJSource (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi
local notation "I" => uniformDJSourceH1 (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
  hγ ha hlo hhi halo hahi
local notation "G" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenKernel_weighted_integrable
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ (Ω : Set (Space (m+1))))
    (hχnonneg : ∀ y, 0 ≤ χ y)
    (Fχ : DerivLp (m+1) 2 (Ω : Set (Space (m+1))))
    (hFχ : (Fχ : Space (m+1) → ℝ) =ᵐ[domainMeasure Ω] χ) :
    ∃ g : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set (Space (m+1))) ∧
      g =ᵐ[domainMeasure Ω] (wkpBaseCoordinateCLM (I Fχ) : Space (m+1) → ℝ) ∧
      ∀ q ∈ Ω, Integrable (fun y => G (q,y) * χ y) (domainMeasure Ω) ∧
        (∫ y, G (q,y) * χ y ∂domainMeasure Ω) ≤ g q := by
  letI : IsFiniteMeasure (domainMeasure Ω) := ⟨by
    change volume.restrict (Ω : Set (Space (m+1))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top⟩
  obtain ⟨g,hg,hgrep⟩ := uniformDJSource_exists_smooth_representative (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb
    p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi Fχ χ hχ.contDiffOn hFχ
  refine ⟨g,hg,hgrep,?_⟩
  intro q hq
  obtain ⟨β,hβ,hβc,hβΩ,hβrange,hβone,hβshrink,hβoff⟩ := exists_euclidean_pole_cutoffs (n := m+1) Ω Ω.isOpen q hq
  let φ (k : ℕ) (y : Space (m+1)) : ℝ := χ y * (1-β k y)
  have hφ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ k) := hχ.mul (contDiff_const.sub (hβ k))
  have hφc (k : ℕ) : HasCompactSupport (φ k) := hχc.mul_right
  have hφmem (k : ℕ) : MemLp (φ k) 2 (domainMeasure Ω) :=
    (hφ k).continuous.memLp_of_hasCompactSupport (hφc k)
  let F (k : ℕ) := (hφmem k).toLp (φ k)
  have hFrep (k : ℕ) : (F k : Space (m+1) → ℝ) =ᵐ[domainMeasure Ω] φ k := (hφmem k).coeFn_toLp
  have hφnonneg (k : ℕ) (y : Space (m+1)) : 0 ≤ φ k y :=
    mul_nonneg (hχnonneg y) (sub_nonneg.mpr (hβrange k y).2)
  have hφle (k : ℕ) (y : Space (m+1)) : φ k y ≤ χ y := by
    change χ y * (1-β k y) ≤ χ y
    calc
      _ ≤ χ y * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 (hβrange k y).1) (hχnonneg y)
      _ = _ := mul_one _
  have hcheck (k : ℕ) : Integrable (fun y => G (q,y) * φ k y) (domainMeasure Ω) ∧
      (∫ y, G (q,y) * φ k y ∂domainMeasure Ω) ≤ g q := by
    have hKΩ : tsupport (φ k) ⊆ (Ω : Set (Space (m+1))) := tsupport_mul_subset_left.trans hχΩ
    have hqK : q ∉ tsupport (φ k) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hβone k] with y hy
      change χ y * (1-β k y) = 0
      rw [hy,sub_self,mul_zero]
    have hFK : ∀ᵐ y ∂domainMeasure Ω, y ∉ tsupport (φ k) → F k y = 0 := by
      filter_upwards [hFrep k] with y hy hyK
      exact hy.trans (image_eq_zero_of_notMem_tsupport hyK)
    obtain ⟨V,hV,hVΩ,hqV,f,hf,hfrep,hint,hintEq⟩ := uniformGreenKernel_compact_source
      Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
      (tsupport (φ k)) (hφc k) hKΩ (F k) hFK q hq hqK
    have horder : ∀ᵐ y ∂domainMeasure Ω, F k y ≤ Fχ y := by
      filter_upwards [hFrep k,hFχ] with y hy hz
      rw [hy,hz]
      exact hφle k y
    have hgrepV : g =ᵐ[SobolevSpace.domainMeasure (m+1) V]
        (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (I Fχ)) : Space (m+1) → ℝ) := by
      filter_upwards [ae_mono (domainMeasure_le hVΩ) hgrep,
        restrictDerivLp_apply_ae hVΩ (wkpBaseCoordinateCLM (I Fχ))] with y hy hz
      exact hy.trans hz.symm
    have hmono := uniform_source_readings_mono (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi S
      (fun H W => (uniformDJSource_weak (n := m+1) Ω (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi H W).2) (F k) Fχ horder V hV hVΩ f g hf.continuousOn
      (hg.continuousOn.mono hVΩ) hfrep hgrepV q hqV
    have hprod : (fun y => G (q,y) * F k y) =ᵐ[domainMeasure Ω] fun y => G (q,y) * φ k y :=
      (hFrep k).mono fun y hy => congrArg (fun t => G (q,y) * t) hy
    exact ⟨hint.congr hprod,((integral_congr_ae hprod).symm.trans hintEq).trans_le hmono⟩
  have hGmeas : Measurable (fun y => G (q,y)) :=
    (uniformGreenKernel_measurable (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi).comp
      (measurable_const.prodMk measurable_id)
  have hGnonneg (y : Space (m+1)) : 0 ≤ G (q,y) :=
    uniformGreenKernel_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi (q,y)
  have hstable (y : Space (m+1)) : ∀ᶠ k : ℕ in atTop, G (q,y) * φ k y = G (q,y) * χ y := by
    by_cases hy : y = q
    · subst y
      filter_upwards with k
      rw [uniformGreenKernel_diagonal (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q]
      simp only [zero_mul]
    · filter_upwards [hβoff y hy] with k hk
      dsimp only [φ]
      rw [hk,sub_zero,mul_one]
  apply WeightedCalderon.integrable_limit_of_nonnegative_integral_bound
    (fun y => G (q,y) * χ y) (fun k y => G (q,y) * φ k y) (g q)
    (hGmeas.mul hχ.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => mul_nonneg (hGnonneg y) (hχnonneg y))
    (fun k => (hcheck k).1) (fun k => Eventually.of_forall fun y => mul_nonneg (hGnonneg y) (hφnonneg k y))
  · exact Eventually.of_forall fun y => by
      rw [tendsto_congr' (hstable y)]
      exact tendsto_const_nhds
  · exact fun k => (hcheck k).2

end WeightedCalderon.GreenSource
end
