module

public import UniformGreenLocalIntegrability
public import PositiveKernelProducts

/-! True joint local Lebesgue L1 integrability across the diagonal of the
actual local Dirichlet candidate. The smooth compact-source majorant gives
a uniform row-integral bound on every compact observation set. Tonelli and
actual product/restriction measure identities prove joint integrability;
no diagonal L2 row is assumed. Includes dimension two and all p>1.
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

 theorem uniformGreenKernel_integrable_compact_product
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKΩ : K ⊆ (Ω : Set (Space (m+1)))) (hLΩ : L ⊆ (Ω : Set (Space (m+1)))) :
    Integrable G ((SobolevSpace.domainMeasure (m+1) K).prod (SobolevSpace.domainMeasure (m+1) L)) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) K) := ⟨by
    change volume.restrict K univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) L) := ⟨by
    change volume.restrict L univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hL.measure_lt_top⟩
  obtain ⟨g,hg,hrows⟩ := uniformGreenKernel_compact_column_bound (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi L hL hLΩ
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKΩ)
  have hrowI : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) K,
      Integrable (fun y => G (x,y)) (SobolevSpace.domainMeasure (m+1) L) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hrows x (hKΩ hx)).1
  have hrowB : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) K,
      (∫ y, G (x,y) ∂SobolevSpace.domainMeasure (m+1) L) ≤ |B|+1 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hb : g x ≤ B := (le_abs_self (g x)).trans (by simpa only [Real.norm_eq_abs] using hB x hx)
    exact (hrows x (hKΩ hx)).2.trans (hb.trans ((le_abs_self B).trans (by linarith)))
  exact integrable_positive_kernel_of_row_bound
    (SobolevSpace.domainMeasure (m+1) K) (SobolevSpace.domainMeasure (m+1) L) G
    (uniformGreenKernel_measurable (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi)
    (uniformGreenKernel_nonnegative (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi)
    hrowI (|B|+1) hrowB

 theorem uniformGreenKernel_integrableOn_isCompact
    (K : Set (Space (m+1) × Space (m+1))) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (Space (m+1))) ×ˢ (Ω : Set (Space (m+1)))) :
    IntegrableOn G K (volume : Measure (Space (m+1) × Space (m+1))) := by
  let A := Prod.fst '' K
  let B := Prod.snd '' K
  have hA : IsCompact A := hK.image continuous_fst
  have hB : IsCompact B := hK.image continuous_snd
  have hAΩ : A ⊆ (Ω : Set (Space (m+1))) := by
    rintro x ⟨q,hq,rfl⟩
    exact (hKΩ hq).1
  have hBΩ : B ⊆ (Ω : Set (Space (m+1))) := by
    rintro y ⟨q,hq,rfl⟩
    exact (hKΩ hq).2
  have hI := uniformGreenKernel_integrable_compact_product (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi A B hA hB hAΩ hBΩ
  change Integrable G ((volume.restrict A).prod (volume.restrict B)) at hI
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hI
  exact IntegrableOn.mono_set (show IntegrableOn G (A ×ˢ B) volume from hI)
    (fun q hq => ⟨⟨q,hq,rfl⟩,⟨q,hq,rfl⟩⟩)

 theorem uniformGreenKernel_integral_compact_product
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKΩ : K ⊆ (Ω : Set (Space (m+1)))) (hLΩ : L ⊆ (Ω : Set (Space (m+1)))) :
    (∫ q, G q ∂(SobolevSpace.domainMeasure (m+1) K).prod (SobolevSpace.domainMeasure (m+1) L)) =
      ∫ x, ∫ y, G (x,y) ∂SobolevSpace.domainMeasure (m+1) L ∂SobolevSpace.domainMeasure (m+1) K :=
  integral_prod G (uniformGreenKernel_integrable_compact_product (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi K L hK hL hKΩ hLΩ)

end WeightedCalderon.GreenSource
end
