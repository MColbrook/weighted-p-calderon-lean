module
public import OriginalGlobalGradientEstimate
public import OriginalInteriorRegularSetSmooth
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-! True pointwise interior bound of the ORIGINAL classical gradient.
The original global AE gradient bound and genuine continuous representative
uniqueness on open positive-volume sets give pointwise bounds on the OPEN
interior. The source-only construction retains actual weak/trace, local
Holder and regular-set infinity statements. No boundary continuity or
ambient boundary Frechet derivative is asserted. Reuse attributed actual
source regularity, original uniqueness and PDEAtlas Apache-2.0 continuous
AE representative uniqueness; Codex AI bound-preserving assembly.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 250000

 theorem continuousOn_norm_le_of_ae_restrict {n : ℕ} {Ω : Set (Space n)}
    (hΩ : IsOpen Ω) {a : Space n → Space n} (ha : ContinuousOn a Ω) (N : ℝ)
    (hN : ∀ᵐ x ∂volume.restrict Ω,‖a x‖ ≤ N) :
    ∀ x ∈ Ω,‖a x‖ ≤ N := by
  have heq : (fun x => min ‖a x‖ N)=ᵐ[volume.restrict Ω] fun x => ‖a x‖ :=
    hN.mono fun x hx => min_eq_left hx
  have heqOn := Measure.eqOn_open_of_ae_eq heq hΩ
    (ha.norm.inf continuousOn_const) ha.norm
  intro x hx
  exact (heqOn hx).symm.trans_le (min_le_right _ _)

 theorem exists_actual_bounded_original_regular_representative {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ N : ℝ,0 < N ∧ ∀ (u : Space n → ℝ) (g : Space n → Space n),
      IsWeakSolution D.carrier p γ u g → SameTrace D.carrier p u f g (gradient f) →
      ∃ v : Space n → ℝ,IsWeakSolution D.carrier p γ v (gradient v) ∧
        SameTrace D.carrier p v f (gradient v) (gradient f) ∧
        ContDiffOn ℝ 1 v (D.carrier : Set (Space n)) ∧
        ContinuousOn (gradient v) (D.carrier : Set (Space n)) ∧
        v =ᵐ[volume.restrict D.carrier] u ∧ gradient v =ᵐ[volume.restrict D.carrier] g ∧
        (∀ x ∈ D.carrier,HasFDerivAt v (innerSL ℝ (gradient v x)) x) ∧
        (∀ x ∈ D.carrier,‖gradient v x‖ ≤ N) ∧
        (∀ (z : Space n) (s : ℝ),0 < s → Metric.closedBall z s ⊆ D.carrier →
          ∃ (r : ℝ) (K α : ℝ≥0),0 < r ∧ r ≤ s ∧ 0 < α ∧ α < 1 ∧
            HolderOnWith K α (gradient v) (Metric.ball z r)) ∧
        IsOpen ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) ∧
        ContDiffOn ℝ ∞ v ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) ∧
        ContDiffOn ℝ ∞ (gradient v) ((D.carrier : Set (Space n)) ∩ {x | gradient v x ≠ 0}) := by
  obtain ⟨N,hN,hBound⟩ := exists_actual_original_global_weak_gradient_bound D hn p hp γ hγ f hf
  refine ⟨N,hN,?_⟩
  intro u g hu ht
  obtain ⟨v,hvsol,hvtrace,hv,ha,hvu,hag,hdv,hHolder,hReg,hSmooth,hGradientSmooth⟩ :=
    original_weak_solution_has_actual_smooth_regular_set D hn p hp γ hγ f hf u g hu ht
  have hAE : ∀ᵐ x ∂volume.restrict (D.carrier : Set (Space n)),‖gradient v x‖ ≤ N := by
    filter_upwards [hBound u g hu ht,hag] with x hx heq
    simpa only [heq] using hx
  have hPoint := continuousOn_norm_le_of_ae_restrict D.carrier.isOpen ha N hAE
  exact ⟨v,hvsol,hvtrace,hv,ha,hvu,hag,hdv,hPoint,hHolder,hReg,hSmooth,hGradientSmooth⟩

end WeightedCalderon.Extension
