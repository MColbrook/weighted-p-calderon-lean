module

public import MetricKernelSecondJetRangeAtPoint
public import LocalGreenJetPairing
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Literal point-pole second jets span the full harmonic jet hyperplane.
The compact-source full range is already proved from the genuine Green law
and scalar UCP. Its actual differentiated integral pairing now shows that
the span of actual columns G(.,y), with y in the SAME compact cap, contains
that entire range. Finite pole labels are then selected without replacing
them by smoothed sources or linear combinations of poles.

Reuse: pinned BSD-3-Clause OpenAICalderon actual second-jet calculus,
Mathlib dual separation and finite independent extraction, and the separately
reviewed actual metric-source range and off-pole integral pairing.
New assembly: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

def compactPoleSecondJet
    {Ω : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (K : Compacts Y) (hKΩ : (K : Set Y) ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPK : P ∉ (K : Set Y)) (y : K) :
    CalderonPatch.ScalarSecondJet (m+1) :=
  CalderonPatch.smoothSecondJet (hΩ.sdiff isClosed_singleton)
    (show P ∈ Ω \ {(y : Y)} from
      ⟨hP,fun he => hPK ((mem_singleton_iff.mp he) ▸ y.property)⟩)
    (fun x => G (x,y)) (hG.harmonic_left hΩ hg (hKΩ y.property)).1

theorem pointPole_secondJet_span_eq_harmonic_kernel
    (hn : 2 ≤ m+1) {Ω : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (P : Y) (hP : P ∈ Ω)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω) :
    Submodule.span ℝ (range (compactPoleSecondJet hΩ hg hG Kcap hKcapΩ P hP hPKcap)) =
      (CalderonPatch.laplaceOnSecondJet g P).ker := by
  classical
  let jet := compactPoleSecondJet hΩ hg hG Kcap hKcapΩ P hP hPKcap
  let S := Submodule.span ℝ (range jet)
  obtain ⟨J,hJ,hRange⟩ := exists_metric_cap_full_secondJet_range_at_point
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap
    hV hVne hVKcap hSmooth
  have hAnnihilate
      (D : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ)
      (hD : ∀ y : Kcap, D (jet y) = 0)
      (f : 𝓓_{Kcap}(Y,ℝ)) : D (J f) = 0 := by
    obtain ⟨O,hO,hPO,_hOΩ,hSm,_hI,hPair⟩ :=
      localGreen_jetFunctional_integral_off_pole
        hΩ hg hG Kcap hKcapΩ P hP hPKcap f D
    calc
      D (J f) = D (CalderonPatch.smoothSecondJet hO hPO
          (compactKernelPotential Kcap (metricVolumeTransposeKernel g G) f) hSm) := by
        rw [hJ]
        congr 1
      _ = ∫ y, (CalderonN.chartVolume g y * f y) *
          localGreenParameterJet hΩ hg hG P hP D y := hPair
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards with y
        change (CalderonN.chartVolume g y * f y) *
          localGreenParameterJet hΩ hg hG P hP D y = (0 : ℝ)
        by_cases hyK : y ∈ (Kcap : Set Y)
        · have hyP : y ≠ P := fun he => hPKcap (he ▸ hyK)
          have hy : y ∈ Ω \ {P} :=
            ⟨hKcapΩ hyK,fun he => hyP (mem_singleton_iff.mp he)⟩
          have hPy : P ∈ Ω \ {y} :=
            ⟨hP,fun he => hyP (mem_singleton_iff.mp he).symm⟩
          have hSym : (fun x => G (y,x)) =ᶠ[𝓝 P] (fun x => G (x,y)) := by
            filter_upwards [(hΩ.sdiff isClosed_singleton).mem_nhds hPy] with x hx
            exact hG.2.1 (y,x)
              ⟨hKcapΩ hyK,hx.1,fun he => hx.2 (mem_singleton_iff.mpr he.symm)⟩
          have hJet :
              CalderonPatch.smoothSecondJet (hΩ.sdiff isClosed_singleton) hPy
                (fun x => G (y,x)) (hG.harmonic_right hΩ hg (hKcapΩ hyK)).1 =
                jet ⟨y,hyK⟩ := by
            exact CalderonPatch.smoothSecondJet_congr_germ
              (hΩ.sdiff isClosed_singleton) (hΩ.sdiff isClosed_singleton)
              hPy hPy (hG.harmonic_right hΩ hg (hKcapΩ hyK)).1
              (hG.harmonic_left hΩ hg (hKcapΩ hyK)).1 hSym
          have hz : localGreenParameterJet hΩ hg hG P hP D y = 0 := by
            dsimp only [localGreenParameterJet]
            rw [dite_eq_left hy]
            rw [hJet]
            exact hD ⟨y,hyK⟩
          rw [hz,mul_zero]
        · have hf0 : f y = 0 := image_eq_zero_of_notMem_tsupport
            (fun ht => hyK (f.tsupport_subset ht))
          rw [hf0,mul_zero,zero_mul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change CalderonPatch.laplaceOnSecondJet g P
      (CalderonPatch.smoothSecondJet _ _ _ _) = 0
    rw [CalderonPatch.smoothSecondJet_laplace]
    exact (hG.harmonic_left hΩ hg (hKcapΩ y.property)).2 P
      ⟨hP,fun he => hPKcap ((mem_singleton_iff.mp he) ▸ y.property)⟩
  · intro v hv
    by_contra hvS
    obtain ⟨D,hDv,hMap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show v ∉ S from hvS) inferInstance
    have hD : ∀ y : Kcap, D (jet y) = 0 := by
      intro y
      have hy : D (jet y) ∈ S.map D :=
        Submodule.mem_map.mpr ⟨jet y,Submodule.subset_span (mem_range_self y),rfl⟩
      rwa [hMap,Submodule.mem_bot] at hy
    obtain ⟨f,hf⟩ := LinearMap.mem_range.mp (hRange.symm ▸ hv)
    have hz := hAnnihilate D hD f
    change D (J.toLinearMap f) = 0 at hz
    rw [hf] at hz
    exact hDv hz

theorem exists_finite_actual_pointPole_secondJet_basis
    (hn : 2 ≤ m+1) {Ω : Set Y} (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (P : Y) (hP : P ∈ Ω)
    (Kcap Kobs : Compacts Y)
    (hKcapΩ : (Kcap : Set Y) ⊆ Ω) (hKobsΩ : (Kobs : Set Y) ⊆ Ω)
    (hKobsP : (Kobs : Set Y) ∈ 𝓝 P) (hPKcap : P ∉ (Kcap : Set Y))
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVKcap : V ⊆ (Kcap : Set Y))
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω) :
    ∃ (k : ℕ) (a : Fin k → Kcap),
      LinearIndependent ℝ (fun i =>
        compactPoleSecondJet hΩ hg hG Kcap hKcapΩ P hP hPKcap (a i)) ∧
      Submodule.span ℝ (range fun i =>
        compactPoleSecondJet hΩ hg hG Kcap hKcapΩ P hP hPKcap (a i)) =
          (CalderonPatch.laplaceOnSecondJet g P).ker := by
  classical
  let L := compactPoleSecondJet hΩ hg hG Kcap hKcapΩ P hP hPKcap
  obtain ⟨ι,a,_,hsp,hLI⟩ := exists_linearIndependent' (K := ℝ) L
  let _ : Finite ι := hLI.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.equivFin ι
  refine ⟨Fintype.card ι,a ∘ d.symm,hLI.comp d.symm d.symm.injective,?_⟩
  have hRange : range (L ∘ (a ∘ d.symm)) = range (L ∘ a) :=
    d.symm.surjective.range_comp (L ∘ a)
  change Submodule.span ℝ (range (L ∘ (a ∘ d.symm))) = _
  rw [hRange,hsp]
  exact pointPole_secondJet_span_eq_harmonic_kernel
    hn hΩ hConn hg hG P hP Kcap Kobs hKcapΩ hKobsΩ hKobsP hPKcap
    hV hVne hVKcap hSmooth

end WeightedCalderon.GreenSource
end
