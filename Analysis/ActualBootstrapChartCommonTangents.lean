module
public import OriginalNoncriticalChartBootstrapState
public import ActualClassicalChartTangentialBoundaryC1
public import ActualFiniteTangentialScalarFamily
/-! The retained SOURCE-DERIVED original chart state constructs all tangential
C1 scalars on ONE common actual halfball, with a common positive exponent
and actual gradient Holder constant and literal all-point closed-face readings.
No tangent solution, common radius/modulus or closed-face gradient identity is
a premise. This is a chart intermediate, not yet the full boundary infinity
endpoint. Attributed original native chart/H2 and genuine linear C1 PDE
proofs, finite actual scalar and continuity proofs reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped NNReal ENNReal InnerProductSpace ContDiff Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_common_tangential_family
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (Cu β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1)
    (hDF : HolderWith Cu β (fderiv ℝ F))
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P) :
    ∃ (w : X → ℝ) (r : ℝ) (a C : ℝ≥0) (θ : Fin (m+1) → X → ℝ),
      w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
        f0 ((s.atlas.chart s.index).symm y))) ∧
      ContDiff ℝ 1 w ∧
      0 < r ∧ r ≤ s.R/8 ∧ r ≤ 1/8 ∧ 0 < a ∧ a < 1 ∧ a ≤ β ∧
      (∀ k,k ≠ Fin.last m → ContDiff ℝ 1 (θ k)) ∧
      (∀ k,k ≠ Fin.last m → HolderOnWith C a (gradient (θ k))
        (closedBall ((s.atlas.chart s.index) P) (2*r)∩{x | 0 ≤ x (Fin.last m)})) ∧
      ∀ k,k ≠ Fin.last m → EqOn (θ k) (fun x => gradient w x k)
        (closedBall ((s.atlas.chart s.index) P) (2*r)∩{x | 0 ≤ x (Fin.last m)}) := by
  let E := s.atlas.chart s.index
  let w : X → ℝ := fun y => s.η.toFun y*(F (E.symm y)-f0 (E.symm y))
  have hEi : ContDiff ℝ 1 (fun y => E.symm y) := s.inverse_smooth.of_le (by simp)
  have hw : ContDiff ℝ 1 w :=
    (s.η.contDiff.of_le (by simp)).mul
      ((hF.comp hEi).sub ((hf0.of_le (by simp)).comp hEi))
  have hLocal : ∀ k : Fin (m+1),k ≠ Fin.last m →
      ∃ (r : ℝ) (a C : ℝ≥0) (θ : X → ℝ),
        0 < r ∧ 0 < a ∧ a < 1 ∧ ContDiff ℝ 1 θ ∧
        HolderWith C a (fderiv ℝ θ) ∧
        θ =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball (E P) r)]
          PDE.partialDeriv k w := by
    intro k hk
    have hk' : k ≠ PDE.Common.lastIndex (n := m+1) := by
      simpa [PDE.Common.lastIndex,Fin.last] using hk
    obtain ⟨v,T,r,α,C,θ,hv,hvC,hT,hr,hrR,hα,hα1,hθ,hθH,hθ0,hθAE⟩ :=
      exists_actual_classical_chart_tangential_boundary_C1 s.atlas s.index
        s.chart_smooth s.inverse_smooth s.η s.χ s.outer_support s.inner_support
        s.actual_core s.V s.W s.chart_base s.chart_zero_trace s.J b f0
        s.flux_smooth hb hf0 s.q s.σ s.rows_original s.local_weak
        F hF s.base_original Cu β hβ hβ1 hDF s.source_original p hp
        s.original_noncritical_range s.S s.S_open s.inner_one
        s.K s.K_compact s.K_convex s.K_subset
        (E P) s.chart_point_boundary s.R_pos s.halfwindow k hk'
    refine ⟨r,α,C,θ,hr,hα,hα1,hθ,hθH,?_⟩
    simpa only [hv,w,E] using hθAE
  obtain ⟨r,a,C,θ,hr,hrR,hr1,ha,ha1,haβ,hθ,hθH,hθEq⟩ :=
    exists_actual_common_tangential_scalar_C1_holder_family (E P) s.R s.R_pos
      β hβ w hw hLocal
  exact ⟨w,r,a,C,θ,rfl,hw,hr,hrR,hr1,ha,ha1,haβ,hθ,hθH,hθEq⟩

end WeightedCalderon.CriticalRegularity
