module
public import MetricGreenDensityReadout
public import NativeMetricGreenGlobalReading
public import NativeDistributionRestriction
public import CompactTestSources
/-! Exact metric source readings of an actual L2 state on a larger
physical domain. The inverse density is placed in the COMPACT TEST,
so no boundedness of the state or arbitrary smooth representative is
assumed. True function-distribution injectivity gives the SAME L2
state almost everywhere. Codex AI; native
LF metric potentials, compact L2 sources and Mathlib L2/injectivity
are reused with their existing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem compactTestSource_inner_on_subdomain
    (Ω S : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E)) (hSΩ : S≤Ω)
    (φ : 𝓓(S,ℝ)) (u : DerivLp n 2 (Ω : Set E)) :
    ⟪compactTestSource Ω hΩb ((TestFunction.monoCLM ℝ : 𝓓(S,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) φ),u⟫_ℝ=
      ∫ x,φ x*u x ∂volume.restrict (S : Set E) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x,φ x*u x ∂volume.restrict (Ω : Set E) := by
      apply integral_congr_ae
      filter_upwards [compactTestSource_ae Ω hΩb
        ((TestFunction.monoCLM ℝ : 𝓓(S,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) φ)] with x hx
      rw [hx,native_test_inclusion_apply hSΩ φ]
      simp only [RCLike.inner_apply,conj_trivial,mul_comm]
    _ = _ := native_compact_test_pairing_restrict S Ω hSΩ (u : E→ℝ) φ

theorem native_metric_source_ae_of_exact_L2_readout
    (hn : 0<n) (Ω S : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hSΩ : S≤Ω) (g : MetricField n) (hg : SmoothMetric univ g)
    (hgS : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hgS Ψ)=
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (f : 𝓓(S,ℝ)) (u : DerivLp n 2 (Ω : Set E))
    (hRead : ∀ φ : 𝓓(S,ℝ),
      T (nativeTensorTest S S φ f)=
        ⟪compactTestSource Ω hΩb
          ((TestFunction.monoCLM ℝ : 𝓓(S,ℝ) →L[ℝ] 𝓓(Ω,ℝ))
            (localNativeTestMultiplier hn S (chartVolume g)
              ((contDiffOn_metric_volume hg).mono (subset_univ _)) φ)),u⟫_ℝ) :
    nativeMetricGreenSourcePotential hn S g hgS T hT f
      =ᵐ[volume.restrict (S : Set E)] (u : E→ℝ) := by
  let v := nativeMetricGreenSourcePotential hn S g hgS T hT f
  have hv : ContDiffOn ℝ ∞ v (S : Set E) :=
    nativeMetricGreenSourcePotential_smooth hn S g hgS T hT f
  have hρ : ∀ x,chartVolume g x≠0 := fun x =>
    (Real.sqrt_pos.mpr (hg.2 x (mem_univ x)).det_pos).ne'
  have hi : ContDiffOn ℝ ∞ (fun x => (chartVolume g x)⁻¹) (S : Set E) :=
    ((contDiffOn_metric_volume hg).inv (fun x _ => hρ x)).mono (subset_univ _)
  have hpair : ∀ φ : 𝓓(S,ℝ),
      (∫ x,φ x*v x ∂volume.restrict (S : Set E))=
        ∫ x,φ x*u x ∂volume.restrict (S : Set E) := by
    intro φ
    let ψ := localNativeTestMultiplier hn S (fun x => (chartVolume g x)⁻¹) hi φ
    have hfix : localNativeTestMultiplier hn S (chartVolume g)
        ((contDiffOn_metric_volume hg).mono (subset_univ _)) ψ=φ := by
      ext x
      change (φ x*(chartVolume g x)⁻¹)*chartVolume g x=φ x
      field_simp [hρ x]
    have h := hRead ψ
    rw [hfix,compactTestSource_inner_on_subdomain Ω S hΩb hSΩ] at h
    rw [nativeMetricGreenSourcePotential_tensor_pairing hn S g hgS T hT] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards with x
    change φ x*v x=(φ x*(chartVolume g x)⁻¹)*(chartVolume g x*v x)
    field_simp [hρ x]
  have hvi : LocallyIntegrableOn v (S : Set E) (volume.restrict (S : Set E)) :=
    hv.continuousOn.locallyIntegrableOn S.isOpen.measurableSet
  have hul : MemLp (u : E→ℝ) 2 (volume.restrict (S : Set E)) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono_set volume hSΩ)
  have hui : LocallyIntegrableOn (u : E→ℝ) (S : Set E)
      (volume.restrict (S : Set E)) :=
    (hul.locallyIntegrable (by norm_num)).locallyIntegrableOn S
  have he : Distribution.ofFun S v (volume.restrict (S : Set E)) ⊤=
      Distribution.ofFun S (u : E→ℝ) (volume.restrict (S : Set E)) ⊤ := by
    ext φ
    rw [Distribution.ofFun_apply hvi,Distribution.ofFun_apply hui]
    simpa only [smul_eq_mul] using hpair φ
  have hae := Distribution.ofFun_injective hvi hui he
  simpa only [Measure.restrict_restrict S.isOpen.measurableSet,inter_self] using hae

end WeightedCalderon.PhysicalExterior
