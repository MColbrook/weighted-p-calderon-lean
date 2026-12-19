module

public import ContinuousBallRange
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences

/-!
# Actual compact uniform gradient subsequences

Mathlib Arzela-Ascoli and its genuine sequential compactness theorem give
a strictly increasing subsequence converging in the bounded-continuous
function space. Its point values agree with any separately proved
pointwise limit of the original sequence. The later capped-source wrapper
must discharge equicontinuity, boundedness and gradient identification;
none is asserted as an original-PDE conclusion by this generic lemma.
Reuse: Mathlib Arzela-Ascoli, Sebastien Gouezel, Mario Carneiro, Yury
Kudryashov and Heather Macbeth (Apache2.0), pinned Mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_uniform_gradient_subsequence_on_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    (F : ℕ → X →ᵇ EuclideanSpace ℝ (Fin n))
    (hEqui : Equicontinuous (fun k x => F k x)) {B : ℝ}
    (hBound : ∀ (k : ℕ) (x : X),‖F k x‖ ≤ B) :
    ∃ (G : X →ᵇ EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 G) := by
  let index (f : Set.range F) : ℕ := Classical.choose f.property
  have hindex (f : Set.range F) : F (index f)=f.1 := Classical.choose_spec f.property
  have heq : (fun (f : Set.range F) (x : X) => F (index f) x)=
      (fun (f : Set.range F) (x : X) => f.1 x) := by
    funext f x
    exact congrArg (fun q : X →ᵇ EuclideanSpace ℝ (Fin n) => q x) (hindex f)
  have hSetEqui : Equicontinuous (fun (f : Set.range F) (x : X) => f.1 x) := by
    rw [← heq]
    exact hEqui.comp index
  have hin : ∀ (f : X →ᵇ EuclideanSpace ℝ (Fin n)) (x : X),f ∈ Set.range F →
      f x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) B := by
    intro f x hf
    obtain ⟨k,rfl⟩ := hf
    simpa only [Metric.mem_closedBall,dist_zero_right] using hBound k x
  have hCompact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : EuclideanSpace ℝ (Fin n)) B)
      (isCompact_closedBall _ _) (Set.range F) hin hSetEqui
  obtain ⟨G,_,φ,hφ,hConv⟩ := hCompact.tendsto_subseq (fun k => subset_closure ⟨k,rfl⟩)
  exact ⟨G,φ,hφ,hConv⟩

theorem uniform_gradient_subsequence_pointwise_unique
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (F : ℕ → X →ᵇ EuclideanSpace ℝ (Fin n)) (G : X →ᵇ EuclideanSpace ℝ (Fin n))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hConv : Tendsto (F ∘ φ) atTop (𝓝 G))
    (x : X) (g : EuclideanSpace ℝ (Fin n))
    (hPoint : Tendsto (fun k : ℕ => F k x) atTop (𝓝 g)) : G x=g := by
  have heval : Continuous (fun f : X →ᵇ EuclideanSpace ℝ (Fin n) => f x) :=
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  exact tendsto_nhds_unique ((heval.tendsto G).comp hConv) (hPoint.comp hφ.tendsto_atTop)


end WeightedCalderon.CriticalRegularity
