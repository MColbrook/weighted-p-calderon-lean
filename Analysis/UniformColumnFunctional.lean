module

public import UniformGreenLocalIntegrability
public import UniformPointSources
public import PositiveSourceResidual

/-! The actual positive Green column defines a linear functional on
compact smooth sources even when the source meets the pole. Together
with the true DJ inverse point functional, off-pole representation
implies a residual supported only on point evaluation. The point-mass
coefficient is not asserted zero here; shrinking operator tests discharge
that separate analytic step. No L2 pole row or desired point law is an
input. New proof: Codex AI. -/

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
local notation "S" => uniformDJSourceH1 (n := m+1) (Ω : Set (Space (m+1)))
  (Nat.succ_pos m) Ω.isOpen hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "reading" => uniformSmoothSourceReading (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenKernel_integrable_mul_smoothTest (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : SmoothTest Ω) : Integrable (fun y => G (q,y) * φ y) (domainMeasure Ω) := by
  let K := tsupport (φ : Space (m+1) → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hKΩ : K ⊆ (Ω : Set (Space (m+1))) := φ.tsupport_subset
  have hI := uniformGreenKernel_integrable_on_compact (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq K hK hKΩ
  obtain ⟨B,hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hprod := hI.mul_bdd φ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hμ : (domainMeasure Ω).restrict K = SobolevSpace.domainMeasure (m+1) K := by
    rw [domainMeasure,Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hKΩ]
  have hi : IntegrableOn (fun y => G (q,y) * φ y) K (domainMeasure Ω) := by
    change Integrable (fun y => G (q,y) * φ y) ((domainMeasure Ω).restrict K)
    rw [hμ]
    exact hprod
  apply hi.integrable_of_forall_notMem_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]

 def uniformGreenColumnIntegral (q : Space (m+1)) (hq : q ∈ Ω) : SmoothTest Ω →ₗ[ℝ] ℝ where
  toFun φ := ∫ y, G (q,y) * φ y ∂domainMeasure Ω
  map_add' φ ψ := by
    change (∫ y, G (q,y) * (φ y + ψ y) ∂domainMeasure Ω) = _
    simp only [mul_add,integral_add
      (uniformGreenKernel_integrable_mul_smoothTest (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ)
      (uniformGreenKernel_integrable_mul_smoothTest (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq ψ)]
  map_smul' t φ := by
    change (∫ y, G (q,y) * (t * φ y) ∂domainMeasure Ω) = _
    simp only [mul_left_comm (G _),integral_const_mul,smul_eq_mul,RingHom.id_apply]

 theorem uniformGreenColumnIntegral_nonnegative (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : SmoothTest Ω) (hφ : ∀ x ∈ Ω, 0 ≤ φ x) :
    0 ≤ uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact mul_nonneg (uniformGreenKernel_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi (q,y)) (hφ y hy)

 theorem uniformSourcePointValue_eq_columnIntegral_off_pole (q : Space (m+1)) (hq : q ∈ Ω)
    (φ : SmoothTest Ω) (hqφ : q ∉ tsupport (φ : Space (m+1) → ℝ)) :
    uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ =
      uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ := by
  let F := compactTestSource Ω hΩb φ
  have hF : ∀ᵐ y ∂domainMeasure Ω, y ∉ tsupport (φ : Space (m+1) → ℝ) → F y = 0 := by
    filter_upwards [compactTestSource_ae Ω hΩb φ] with y hy hout
    exact hy.trans (image_eq_zero_of_notMem_tsupport hout)
  obtain ⟨V,hV,hVΩ,hqV,f,hf,hfrep,hi,he⟩ := uniformGreenKernel_compact_source (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi (tsupport (φ : Space (m+1) → ℝ)) φ.hasCompactSupport φ.tsupport_subset
    F hF q hq hqφ
  have hrep := uniformSmoothSourceReading_ae (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ
  have hread : f =ᵐ[SobolevSpace.domainMeasure (m+1) V] reading φ := by
    filter_upwards [hfrep,restrictDerivLp_apply_ae hVΩ (wkpBaseCoordinateCLM (S F)),
      ae_mono (domainMeasure_le hVΩ) hrep] with y hfy hry hφy
    change f y = restrictDerivLp hVΩ (wkpBaseCoordinateCLM (S F)) y at hfy
    rw [hry] at hfy
    exact hfy.trans hφy.symm
  have hsame := Measure.eqOn_open_of_ae_eq hread hV hf.continuousOn
    ((uniformSmoothSourceReading_smooth (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi φ).continuousOn.mono hVΩ) hqV
  change reading φ q = ∫ y, G (q,y) * φ y ∂domainMeasure Ω
  calc
    _ = f q := hsame.symm
    _ = ∫ y, G (q,y) * F y ∂domainMeasure Ω := he.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [compactTestSource_ae Ω hΩb φ] with y hy
      rw [show F y = φ y from hy]

 theorem uniformSourcePointValue_residual_eq_mul_value (q : Space (m+1)) (hq : q ∈ Ω)
    (η : SmoothTest Ω) (hηq : η q = 1) (φ : SmoothTest Ω) :
    uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ -
      uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq φ =
      φ q * (uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq η -
        uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq η) := by
  exact positive_source_residual_eq_mul_value
    (uniformSourcePointValue (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq)
    (uniformGreenColumnIntegral (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq)
    (uniformSourcePointValue_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq)
    (uniformGreenColumnIntegral_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq)
    q hq (uniformSourcePointValue_eq_columnIntegral_off_pole (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi q hq)
    η hηq φ

end WeightedCalderon.GreenSource
end
