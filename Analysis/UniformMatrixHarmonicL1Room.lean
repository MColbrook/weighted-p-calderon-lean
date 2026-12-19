module
public import UniformHarmonicL1Readings
public import MatrixHarmonicCutoffGeometry
public import CompactPositiveMatrixEllipticity
public import NativeDistributionRestriction
import Mathlib.Tactic

/-! A fixed smooth SPD operator has a uniform interior harmonic L1 bound.
The native coefficient classes, ellipticity band, annular cutoff geometry and
positive inner room are constructed before every rough harmonic reading.
The reading may be only locally integrable; no continuity or parameter
smoothness is assumed. New assembly Codex AI, reusing the
independently reviewed UHL proof by Codex AI and attributed native elliptic tools. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions Sobolev Matrix.Norms.Elementwise
open SobolevSpace.GraphSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_uniform_matrix_harmonic_L1_room
    (Ω : Opens E) (hn : 0<n)
    (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩc : IsCompact (closure (Ω : Set E)))
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x=a j i x)
    (hp : ∀ x∈closure (Ω : Set E),Matrix.PosDef (fun i j => a i j x))
    (q0 : E) (hq0 : q0∈(Ω : Set E)) :
    ∃ (O : Opens E) (r C : ℝ),q0∈(O : Set E) ∧ O≤Ω ∧ 0<r ∧ 0≤C ∧
      closedBall q0 r⊆(O : Set E) ∧
      ∀ (H : E → ℝ) (M : ℝ),0≤M →
        LocallyIntegrableOn H (Ω : Set E) →
        IntegrableOn H (Ω : Set E) →
        (∫ x in (Ω : Set E),‖H x‖)≤M →
        (∀ phi : 𝓓(Ω,ℝ),
          Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
            (matrixTestOperator a ha Ω phi)=0) →
        ∃ v : E → ℝ,ContDiffOn ℝ ∞ v (O : Set E) ∧
          (∀ x∈(O : Set E),CalderonN.Elliptic.Lop a v x=0) ∧
          H =ᵐ[volume.restrict (O : Set E)] v ∧
          ∀ x∈closedBall q0 r,‖v x‖≤M*C := by
  have hac : Continuous (fun x => fun i j => a i j x) :=
    continuous_pi (fun i => continuous_pi (fun j => (ha i j).continuous))
  obtain ⟨lo,hi,he⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (closure (Ω : Set E)) hΩc (fun x => fun i j => a i j x) hac.continuousOn hp
  have heΩ := he.mono_set (show (Ω : Set E)⊆closure (Ω : Set E) from subset_closure)
  let A := genericMatrixEntryLp Ω hac heΩ
  have hA := genericMatrixEntryLp_elliptic Ω hac heΩ
  have hArep := genericMatrixEntryLp_ae Ω hac heΩ
  obtain ⟨O,hqO,hOΩ,K,hOK,V,hV,hVc,hVΩ,U,hU,hUc,hUV,hKU,
    L,hLU,χ,hχ,hχc,hχV,W,hW,hOW,hχW,hAnnulus⟩ :=
      exists_matrix_harmonic_cutoff_geometry Ω q0 hq0
  obtain ⟨e,hepos,heO⟩ := Metric.isOpen_iff.mp O.isOpen q0 hqO
  let r : ℝ := e/2
  have hr : 0<r := by dsimp [r]; linarith
  have hPO : closedBall q0 r⊆(O : Set E) :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans heO
  have hUΩ : U⊆(Ω : Set E) :=
    subset_closure.trans (hUV.trans (subset_closure.trans hVΩ))
  have hLΩ : (L : Set E)⊆(Ω : Set E) := hLU.trans hUΩ
  obtain ⟨C,hC,hSmooth⟩ :=
    exists_harmonic_distribution_local_smooth_reading_uniform_L1_mass_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU (fun x hx => hp x (subset_closure (hUΩ hx)))
      L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus
      (closedBall q0 r) (isCompact_closedBall _ _) hPO
      (fun x hx => hp x (subset_closure (hOΩ hx)))
  refine ⟨O,r,C,hqO,hOΩ,hr,hC,hPO,?_⟩
  intro H M hM hHL hHI hMass hHarm
  let T : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
  have hHR : LocallyIntegrableOn H (Ω : Set E)
      (volume.restrict (Ω : Set E)) := hHL.mono_measure Measure.restrict_le_self
  have hRead : T.comp (TestFunction.monoCLM ℝ :
      𝓓(⟨U,hU⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=
      Distribution.ofFun ⟨U,hU⟩ H (volume.restrict U) ⊤ :=
    native_ofFun_restrict ⟨U,hU⟩ Ω hUΩ H hHR
  have hMassL : (∫ x in (L : Set E),‖H x‖)≤M :=
    (setIntegral_mono_set hHI.norm
      (Filter.Eventually.of_forall (fun x => norm_nonneg (H x)))
      (Filter.Eventually.of_forall hLΩ)).trans hMass
  obtain ⟨v,hv,hPDE,hRep,hBound⟩ :=
    hSmooth T M hM H (hHL.mono_set hUΩ) hRead hMassL hHarm
  have hRestrict := native_ofFun_restrict O Ω hOΩ H hHR
  have heq : Distribution.ofFun O H (volume.restrict (O : Set E)) ⊤=
      Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ :=
    hRestrict.symm.trans hRep
  have hHRO : LocallyIntegrableOn H (O : Set E)
      (volume.restrict (O : Set E)) :=
    (hHL.mono_set hOΩ).mono_measure Measure.restrict_le_self
  have hvRO : LocallyIntegrableOn v (O : Set E)
      (volume.restrict (O : Set E)) :=
    hv.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hae := Distribution.ofFun_injective hHRO hvRO heq
  have hae' : H =ᵐ[volume.restrict (O : Set E)] v := by
    simpa only [Measure.restrict_restrict O.isOpen.measurableSet,Set.inter_self] using hae
  exact ⟨v,hv,hPDE,hae',hBound⟩

end WeightedCalderon.DistributionRegularity
