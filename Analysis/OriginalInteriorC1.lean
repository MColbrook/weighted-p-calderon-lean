module

public import OriginalLocalC1
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-!
# Coherent actual original interior C1 representatives for p at least two

The actual original local C1 construction supplies every member of an open
cover. The pinned PDEAtlas local-representative gluing theorem constructs
one scalar representative and one continuous gradient representative.
Open-positive-measure uniqueness identifies their local versions and
therefore their actual Frechet derivative. Every local compactness and
PDE regularity input has been proved in the source construction.
The conclusion concerns the open interior, not the closure or 1<p<2.
Reuse: PDEAtlas Apache2.0 local representative gluing; Mathlib uniqueness
of continuous a.e. representatives on open sets. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem original_weak_solution_has_interior_C1_representative_of_two_le {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp2 : 2 ≤ p) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u : Space n → ℝ) (g : Space n → Space n)
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f g (gradient f)) :
    ∃ (v : Space n → ℝ) (a : Space n → Space n),
      ContDiffOn ℝ 1 v (D.carrier : Set (Space n)) ∧
      ContinuousOn a (D.carrier : Set (Space n)) ∧
      v =ᵐ[volume.restrict D.carrier] u ∧ a =ᵐ[volume.restrict D.carrier] g ∧
      ∀ x ∈ D.carrier,HasFDerivAt v (innerSL ℝ (a x)) x := by
  have hLocal (x : Space n) (hx : x ∈ D.carrier) :
      ∃ s : ℝ,0 < s ∧ ball x s ⊆ D.carrier ∧
        ∃ (v : Space n → ℝ) (a : Space n → Space n),
          Continuous v ∧ Continuous a ∧ ContDiffOn ℝ 1 v (ball x s) ∧
          v =ᵐ[volume.restrict (ball x s)] u ∧ a =ᵐ[volume.restrict (ball x s)] g ∧
          ∀ y ∈ ball x s,HasFDerivAt v (innerSL ℝ (a y)) y := by
    obtain ⟨r,hr,hbr⟩ := Metric.isOpen_iff.mp D.carrier.isOpen x hx
    have hClosed : closedBall x (r/2) ⊆ D.carrier := by
      intro y hy
      apply hbr
      change dist y x < r
      have hy' : dist y x ≤ r/2 := hy
      linarith
    obtain ⟨s,hs,hsr,v,a,hv,ha,hvC,hva,haa,hvd⟩ :=
      original_weak_solution_has_local_C1_representative_of_two_le
        D hn p hp2 γ hγ f hf u g hu ht x (r/2) (by linarith) hClosed
    exact ⟨s,hs,(ball_subset_closedBall.trans (closedBall_subset_closedBall hsr)).trans hClosed,
      v,a,hv,ha,hvC,hva,haa,hvd⟩
  have hScalar (x : Space n) (hx : x ∈ D.carrier) :
      ∃ N : Set (Space n),IsOpen N ∧ x ∈ N ∧ N ⊆ D.carrier ∧
        ∃ v : Space n → ℝ,ContDiffOn ℝ 1 v N ∧ v =ᵐ[volume.restrict N] u := by
    obtain ⟨s,hs,hSΩ,v,a,hv,ha,hvC,hva,haa,hvd⟩ := hLocal x hx
    exact ⟨ball x s,isOpen_ball,mem_ball_self hs,hSΩ,v,hvC,hva⟩
  have hVector (x : Space n) (hx : x ∈ D.carrier) :
      ∃ N : Set (Space n),IsOpen N ∧ x ∈ N ∧ N ⊆ D.carrier ∧
        ∃ a : Space n → Space n,ContDiffOn ℝ 0 a N ∧ a =ᵐ[volume.restrict N] g := by
    obtain ⟨s,hs,hSΩ,v,a,hv,ha,hvC,hva,haa,hvd⟩ := hLocal x hx
    exact ⟨ball x s,isOpen_ball,mem_ball_self hs,hSΩ,a,contDiffOn_zero.mpr ha.continuousOn,haa⟩
  obtain ⟨v,hvAt,hva⟩ := MeasureTheory.exists_contDiffAt_ae_eq_of_locally (𝕜 := ℝ) hScalar
  obtain ⟨a,haAt,haa⟩ := MeasureTheory.exists_contDiffAt_ae_eq_of_locally (𝕜 := ℝ) hVector
  have hvC : ContDiffOn ℝ 1 v (D.carrier : Set (Space n)) :=
    fun x hx => (hvAt x hx).contDiffWithinAt
  have haC : ContinuousOn a (D.carrier : Set (Space n)) :=
    fun x hx => (haAt x hx).continuousAt.continuousWithinAt
  refine ⟨v,a,hvC,haC,hva,haa,?_⟩
  intro x hx
  obtain ⟨s,hs,hSΩ,v0,a0,hv0,ha0,hv0C,hv0a,ha0a,hv0d⟩ := hLocal x hx
  have hVSmall : v =ᵐ[volume.restrict (ball x s)] u :=
    hva.filter_mono (ae_mono (Measure.restrict_mono hSΩ le_rfl))
  have hASmall : a =ᵐ[volume.restrict (ball x s)] g :=
    haa.filter_mono (ae_mono (Measure.restrict_mono hSΩ le_rfl))
  have hVeq : EqOn v v0 (ball x s) := Measure.eqOn_open_of_ae_eq
    (hVSmall.trans hv0a.symm)
    isOpen_ball (hvC.continuousOn.mono hSΩ) hv0.continuousOn
  have hAeq : EqOn a a0 (ball x s) := Measure.eqOn_open_of_ae_eq
    (hASmall.trans ha0a.symm)
    isOpen_ball (haC.mono hSΩ) ha0.continuousOn
  have hNear : v =ᶠ[𝓝 x] v0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hs)] with y hy
    exact hVeq hy
  have hd := (hv0d x (mem_ball_self hs)).congr_of_eventuallyEq hNear
  rw [← hAeq (mem_ball_self hs)] at hd
  exact hd


end WeightedCalderon.CriticalRegularity
