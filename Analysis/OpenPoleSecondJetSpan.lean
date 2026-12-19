module

public import PointPoleSecondJetSpan
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! Full jet span and actual finite pole bases in ANY prescribed nonempty
open source region inside the kernel domain, avoiding the observation point.
The compact cap and observation neighborhood are constructed, rather than
supplied. All selected poles remain literal points in the prescribed open set.
The remaining compact-potential smoothness hypothesis is explicit.
Reuse: actual reviewed Green jet range/pairing, Mathlib proper-space closed
balls and finite independent extraction. Author: Codex AI primary Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

def openPoleSecondJet
    {Ω S : Set Y} (hΩ : IsOpen Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (hSΩ : S ⊆ Ω) (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S) (y : S) :
    CalderonPatch.ScalarSecondJet (m+1) :=
  CalderonPatch.smoothSecondJet (hΩ.sdiff isClosed_singleton)
    (show P ∈ Ω \ {(y : Y)} from
      ⟨hP,fun he => hPS ((mem_singleton_iff.mp he) ▸ y.property)⟩)
    (fun x => G (x,y)) (hG.harmonic_left hΩ hg (hSΩ y.property)).1

theorem open_pointPole_secondJet_span_eq_harmonic_kernel
    (hn : 2 ≤ m+1) {Ω S : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S)
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω) :
    Submodule.span ℝ (range (openPoleSecondJet hΩ hg hG hSΩ P hP hPS)) =
      (CalderonPatch.laplaceOnSecondJet g P).ker := by
  obtain ⟨y,hy⟩ := hSne
  obtain ⟨r,hr,hBr⟩ := Metric.isOpen_iff.mp hS y hy
  let Kcap : Compacts Y := ⟨closedBall y (r/2),isCompact_closedBall _ _⟩
  have hKcapS : (Kcap : Set Y) ⊆ S := by
    intro x hx
    apply hBr
    change dist x y < r
    have hd : dist x y ≤ r/2 := hx
    linarith
  obtain ⟨R,hR,hBR⟩ := Metric.isOpen_iff.mp hΩ P hP
  let Kobs : Compacts Y := ⟨closedBall P (R/2),isCompact_closedBall _ _⟩
  have hKobsΩ : (Kobs : Set Y) ⊆ Ω := by
    intro x hx
    apply hBR
    change dist x P < R
    have hd : dist x P ≤ R/2 := hx
    linarith
  have hCapSpan := pointPole_secondJet_span_eq_harmonic_kernel
    hn hΩ hConn hg hG P hP Kcap Kobs (hKcapS.trans hSΩ) hKobsΩ
    (closedBall_mem_nhds P (by positivity : 0 < R/2))
    (fun hx => hPS (hKcapS hx))
    isOpen_ball (nonempty_ball.mpr (by positivity : 0 < r/2))
    ball_subset_closedBall hSmooth
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    change CalderonPatch.laplaceOnSecondJet g P
      (CalderonPatch.smoothSecondJet _ _ _ _) = 0
    rw [CalderonPatch.smoothSecondJet_laplace]
    exact (hG.harmonic_left hΩ hg (hSΩ z.property)).2 P
      ⟨hP,fun he => hPS ((mem_singleton_iff.mp he) ▸ z.property)⟩
  · rw [← hCapSpan]
    apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z,hKcapS z.property⟩,rfl⟩

theorem exists_finite_actual_open_pointPole_secondJet_basis
    (hn : 2 ≤ m+1) {Ω S : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S)
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω) :
    ∃ (k : ℕ) (a : Fin k → S),
      Function.Injective a ∧
      LinearIndependent ℝ (fun i => openPoleSecondJet hΩ hg hG hSΩ P hP hPS (a i)) ∧
      Submodule.span ℝ (range fun i => openPoleSecondJet hΩ hg hG hSΩ P hP hPS (a i)) =
        (CalderonPatch.laplaceOnSecondJet g P).ker := by
  classical
  let L := openPoleSecondJet hΩ hg hG hSΩ P hP hPS
  obtain ⟨ι,a,_,hsp,hLI⟩ := exists_linearIndependent' (K := ℝ) L
  let _ : Finite ι := hLI.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let d := Fintype.equivFin ι
  have hLI' := hLI.comp d.symm d.symm.injective
  refine ⟨Fintype.card ι,a ∘ d.symm,?_,hLI',?_⟩
  · intro i j hij
    apply hLI'.injective
    exact congrArg L hij
  · have hRange : range (L ∘ (a ∘ d.symm)) = range (L ∘ a) :=
      d.symm.surjective.range_comp (L ∘ a)
    change Submodule.span ℝ (range (L ∘ (a ∘ d.symm))) = _
    rw [hRange,hsp]
    exact open_pointPole_secondJet_span_eq_harmonic_kernel
      hn hΩ hConn hg hG hS hSne hSΩ P hP hPS hSmooth

theorem open_pointPole_value_and_first_jets_unrestricted
    (hn : 2 ≤ m+1) {Ω S : Set Y}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω)
    {g : CalderonN.MetricField (m+1)} (hg : CalderonN.SmoothMetric Ω g)
    {G : Y × Y → ℝ} (hG : CalderonN.GreenGerm Ω g G)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (P : Y) (hP : P ∈ Ω) (hPS : P ∉ S)
    (hSmooth : ∀ (K : Compacts Y), (K : Set Y) ⊆ Ω →
      ∀ f : 𝓓_{K}(Y,ℝ), ContDiffOn ℝ ∞
        (compactKernelPotential K (metricVolumeTransposeKernel g G) f) Ω)
    (c : ℝ) (b : Fin (m+1) → ℝ) :
    ∃ v ∈ Submodule.span ℝ (range (openPoleSecondJet hΩ hg hG hSΩ P hP hPS)),
      v.1 = c ∧ v.2.1 = b := by
  obtain ⟨w,hw,hLw⟩ := CalderonPatch.exists_harmonicJet_with_first g P (hg.2 P hP) b
  let v : CalderonPatch.ScalarSecondJet (m+1) := (c,w.2.1,w.2.2)
  have hLv : CalderonPatch.laplaceOnSecondJet g P v = 0 := by
    have he : CalderonPatch.laplaceOnSecondJet g P v =
        CalderonPatch.laplaceOnSecondJet g P w := by
      rw [CalderonPatch.laplaceOnSecondJet_apply,CalderonPatch.laplaceOnSecondJet_apply]
    exact he.trans hLw
  refine ⟨v,?_,rfl,hw⟩
  rw [open_pointPole_secondJet_span_eq_harmonic_kernel
    hn hΩ hConn hg hG hS hSne hSΩ P hP hPS hSmooth]
  exact LinearMap.mem_ker.mpr hLv

end WeightedCalderon.GreenSource
end
