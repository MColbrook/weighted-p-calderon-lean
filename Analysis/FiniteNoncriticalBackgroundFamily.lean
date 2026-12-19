module

public import SourceDatumCoefficientNeighborhood
public import WeakDirichletGradientMapContinuity
public import CompactBackgroundCover

/-!
# Actual finite noncritical backgrounds under uniform source-family equicontinuity

The source Theorem 1.2 CONSTRUCTS every seed datum. Actual weak equations,
same-datum traces and the coefficient error controller prove continuity of
the chosen gradient maps. The previously checked compact-cover theorem then
constructs finitely many fixed smooth compact data and ONE positive margin.

The remaining analytic hypothesis is genuine closure equicontinuity of the
weak-gradient family for each fixed datum. The coefficient controller describes
coefficient C0 continuity; it is not a solution stability certificate. This
conditional assembly does not establish the missing uniform boundary estimates,
a C1 realization of every original weak solution, or the Schauder/IFT prose.
Author: Codex AI. Reuse: the attributed fully checked noncritical datum
construction, actual variational/trace/Ascoli chain and CompactBackgroundCover.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_finite_noncritical_backgrounds_of_equicontinuous_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x, SmoothPositiveWeight D.carrier (γ x))
    (σ : X → X → ℝ)
    (hσ : ∀ x₀ x, 0 ≤ σ x₀ x)
    (hσcont : ∀ x, ContinuousAt (σ x) x)
    (hσzero : ∀ x, σ x x = 0)
    (hclose : ∀ x₀ x, ∀ᵐ y ∂domainMeasure D.carrier,
      |γ x y - γ x₀ y| ≤ σ x₀ x)
    (U : X → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) → Space n → ℝ)
    (G : X → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) → Space n → Space n)
    (hU : ∀ x f, IsWeakSolution D.carrier p (γ x) (U x f) (G x f))
    (htrace : ∀ x f, SameTrace D.carrier p (U x f) (f : Space n → ℝ)
      (G x f) (gradient (f : Space n → ℝ)))
    (heq : ∀ f, Equicontinuous
      (fun x (y : closure (D.carrier : Set (Space n))) => G x f y)) :
    ∃ (N : ℕ) (f : Fin N → SmoothTest (⊤ : TopologicalSpace.Opens (Space n))) (c : ℝ),
      1 ≤ N ∧ 0 < c ∧
      ∀ x ∈ K, ∃ i : Fin N,
        IsWeakSolution D.carrier p (γ x) (U x (f i)) (G x (f i)) ∧
        SameTrace D.carrier p (U x (f i)) ((f i) : Space n → ℝ)
          (G x (f i)) (gradient ((f i) : Space n → ℝ)) ∧
        ∀ y ∈ closure (D.carrier : Set (Space n)),
          c ≤ ‖G x (f i) y‖ ∧ G x (f i) y ≠ 0 := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  letI : CompactSpace (closure (D.carrier : Set (Space n))) :=
    isCompact_iff_compactSpace.mp D.bounded.isCompact_closure
  letI : Nonempty (closure (D.carrier : Set (Space n))) :=
    ⟨⟨D.nonempty.choose, subset_closure D.nonempty.choose_spec⟩⟩
  let F : X → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) →
      C(closure (D.carrier : Set (Space n)), Space n) :=
    fun x f => ⟨fun y => G x f y, (heq f).continuous x⟩
  have hcont (x₀ : X) (f : SmoothTest (⊤ : TopologicalSpace.Opens (Space n))) :
      ContinuousAt (fun x => F x f) x₀ := by
    have hfm : MemW1p D.carrier p (f : Space n → ℝ)
        (gradient (f : Space n → ℝ)) :=
      Nonlinear.memW1p_of_smooth_near_closure D p
        (⊤ : TopologicalSpace.Opens (Space n)) (subset_univ _)
        (f : Space n → ℝ) f.contDiff.contDiffOn
    exact actual_weakDirichlet_gradient_map_continuousAt D hn p hp γ x₀ (hγ x₀)
      (f : Space n → ℝ) hfm (fun x => U x f) (fun x => G x f)
      (fun x => (hγ x).aestronglyMeasurable) (fun x => hU x f)
      (fun x => htrace x f) (σ x₀) (hσ x₀) (hσcont x₀) (hσzero x₀)
      (hclose x₀) (heq f)
  have hseed : ∀ x₀ ∈ K, ∃ f : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)),
      ContinuousAt (fun x => F x f) x₀ ∧ ∀ y, F x₀ f y ≠ 0 := by
    intro x₀ _hx₀
    obtain ⟨f₀, w, W, hf₀, hfc₀, _hfm, _hw, _ht, _hfw, _hclosed, _hws,
      _hne, _hpde, _huniq, hfamily⟩ :=
      Nonlinear.exists_smooth_source_datum_with_noncritical_weight_neighborhood
        D hn p hp (γ x₀) (hγ x₀)
    let f : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) :=
      ⟨f₀, hf₀, hfc₀, subset_univ _⟩
    obtain ⟨r, c, hr, hc, hbound⟩ := hfamily γ
      (fun x => U x f) (fun x => G x f) (σ x₀)
      (fun x => (hγ x).aestronglyMeasurable) (fun x => hU x f)
      (fun x => htrace x f) (hσ x₀) (hclose x₀) (heq f)
    have hsmall : σ x₀ x₀ < r := by simpa only [hσzero] using hr
    refine ⟨f, hcont x₀ f, ?_⟩
    intro y
    exact (hbound x₀ hsmall y y.property).2
  obtain ⟨N, f, c, hN, hc, hcover⟩ :=
    CompactBackground.exists_indexed_uniform_nonvanishing_tests K hK hKne F hseed
  refine ⟨N, f, c, hN, hc, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  refine ⟨i, hU x (f i), htrace x (f i), ?_⟩
  intro y hy
  have hb : c ≤ ‖G x (f i) y‖ := hi ⟨y, hy⟩
  exact ⟨hb, norm_pos_iff.mp (lt_of_lt_of_le hc hb)⟩

end WeightedCalderon.WeakProblem
