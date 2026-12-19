module
public import CompactGradientSubsequence
public import HolderDerivativeComposition
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Genuine compact uniform subsequences for finite-dimensional scalar jets,
actual scalar derivative identification under uniform jet convergence, and
same-constant Holder passage to a true pointwise limit.
The first proof adapts Analytic AI's attributed CompactGradientSubsequence
from Euclidean target to ANY proper normed target (including scalar/jet pairs),
using the same proved Mathlib Arzela-Ascoli theorem. Scalar derivatives are
identified by Mathlib's actual uniform derivative-limit theorem, never by
declaring a vector limit to be a scalar gradient.
Codex AI; Mathlib/earlier AI proofs attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_uniform_bounded_subsequence_on_compact
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] [ProperSpace Y]
    (F : ℕ → X →ᵇ Y) (hEqui : Equicontinuous (fun k x => F k x))
    (B : ℝ) (hBound : ∀ k x,‖F k x‖ ≤ B) :
    ∃ (G : X →ᵇ Y) (φ : ℕ → ℕ),StrictMono φ ∧ Tendsto (F ∘ φ) atTop (nhds G) := by
  classical
  let index (f : Set.range F) : ℕ := Classical.choose f.property
  have hindex (f : Set.range F) : F (index f) = f.1 := Classical.choose_spec f.property
  have heq : (fun (f : Set.range F) (x : X) => F (index f) x) =
      (fun (f : Set.range F) (x : X) => f.1 x) := by
    funext f x
    exact congrArg (fun q : X →ᵇ Y => q x) (hindex f)
  have hSetEqui : Equicontinuous (fun (f : Set.range F) (x : X) => f.1 x) := by
    rw [←heq]
    exact hEqui.comp index
  have hin : ∀ (f : X →ᵇ Y) x,f ∈ Set.range F → f x ∈ closedBall (0 : Y) B := by
    intro f x hf
    obtain ⟨k,rfl⟩ := hf
    simpa only [Metric.mem_closedBall,dist_zero_right] using hBound k x
  have hCompact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) B)
      (isCompact_closedBall _ _) (Set.range F) hin hSetEqui
  obtain ⟨G,hG,φ,hφ,hConv⟩ := hCompact.tendsto_subseq
    (fun k => subset_closure ⟨k,rfl⟩)
  exact ⟨G,φ,hφ,hConv⟩

theorem actual_scalar_derivative_of_uniform_actual_jet_limits
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → E → ℝ) (hDiff : ∀ j,Differentiable ℝ (f j))
    (u : E → ℝ) (J : E → E →L[ℝ] ℝ) (P : E) (R : ℝ)
    (hValue : TendstoUniformlyOn f u atTop (closedBall P R))
    (hJet : TendstoUniformlyOn (fun j => fderiv ℝ (f j)) J atTop (closedBall P R)) :
    ∀ x ∈ ball P R,HasFDerivAt u (J x) x := by
  intro x hx
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hJet.mono ball_subset_closedBall)
    (fun j y hy => (hDiff j y).hasFDerivAt)
    (fun y hy => hValue.tendsto_at (ball_subset_closedBall hy)) hx

theorem actual_holderOn_limit_of_pointwise_holder_family
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (S : Set X) (f : ℕ → X → Y) (g : X → Y) (C a : ℝ≥0)
    (hHolder : ∀ j,HolderOnWith C a (f j) S)
    (hPoint : ∀ x ∈ S,Tendsto (fun j => f j x) atTop (nhds (g x))) :
    HolderOnWith C a g S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hn : Tendsto (fun j => ‖f j x-f j y‖) atTop (nhds ‖g x-g y‖) :=
    ((hPoint x hx).sub (hPoint y hy)).norm
  apply le_of_tendsto hn
  exact Filter.Eventually.of_forall (fun j => by
    simpa only [dist_eq_norm] using (hHolder j).dist_le hx hy)

end WeightedCalderon.CriticalRegularity
