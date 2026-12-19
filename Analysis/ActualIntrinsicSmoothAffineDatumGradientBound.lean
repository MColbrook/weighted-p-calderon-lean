module
public import ActualOriginalAffineDatumGradientBound
public import SourceBoundaryC2Holder
/-! Genuine ALL smooth-frontier data for D020. Two actual compact smooth
ambient lifts are constructed ONCE before the common gradient bound and
all affine parameters/weak states. Exact frontier values are retained;
no caller ambient-lift or norm certificate. Codex AI.
The full smooth-frontier/ambient equivalence is the accepted atlas parent. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem exists_actual_intrinsic_smooth_affine_uniform_gradient_bound
    {m : ℕ} [Fact (0 < m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p) (γ : Space (m+1) → ℝ)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (f h : frontier (D.carrier : Set (Space (m+1))) → ℝ)
    (hf : SourceSmoothBoundaryFunction D f) (hh : SourceSmoothBoundaryFunction D h) :
    ∃ (F H : Space (m+1) → ℝ) (N : ℝ),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      (∀ P : frontier (D.carrier : Set (Space (m+1))), F P = f P ∧ H P = h P) ∧
      (∀ t : ℝ, ∀ P : frontier (D.carrier : Set (Space (m+1))),
        (F+t•H) P = f P+t*h P) ∧
      0 < N ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ (u : Space (m+1) → ℝ) (g : Space (m+1) → Space (m+1)),
          IsWeakSolution D.carrier p γ u g →
          SameTrace D.carrier p u (F+t•H) g (gradient (F+t•H)) →
          eLpNormEssSup g (volume.restrict (D.carrier : Set (Space (m+1)))) ≤
            ENNReal.ofReal N := by
  obtain ⟨F,hF,hFc,hFRead⟩ := (source_smooth_boundary_iff_compact_ambient D f).mp hf
  obtain ⟨H,hH,hHc,hHRead⟩ := (source_smooth_boundary_iff_compact_ambient D h).mp hh
  obtain ⟨N,hN,hBound⟩ :=
    exists_actual_original_uniform_affine_Linfty_gradient_bound D hn p hp γ hγ F H hF hH
  refine ⟨F,H,N,hF,hFc,hH,hHc,?_,?_,hN,hBound⟩
  · exact fun P => ⟨hFRead P,hHRead P⟩
  · intro t P
    change F P+t*H P = f P+t*h P
    rw [hFRead P,hHRead P]

end WeightedCalderon.Extension
end
