module
public import Proof.CalderonN.GeodesicFlow
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic
/-! Actual interior agreement of two smooth ambient metric representatives
forces their genuine first derivatives and geodesic sprays to agree up to
the true closed interior. No derivative or spray certificate is assumed.
Codex AI; Mathlib germ differentiation and closure
continuity, with the literal pinned Christoffel/spray definitions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_fderiv_eq_on_closed_interior_of_smooth_agreement
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω V : Set E) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (f g : E→F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hEq : EqOn f g (closure Ω∩V)) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) (closure Ω∩V) := by
  have hFD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hGD : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hClosed : IsClosed {x | fderiv ℝ f x=fderiv ℝ g x} :=
    isClosed_eq hFD hGD
  have hInner : Ω∩V ⊆ {x | fderiv ℝ f x=fderiv ℝ g x} := by
    intro x hx
    have hGerm : f =ᶠ[𝓝 x] g :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ω∩V,(hΩ.inter hV).mem_nhds hx,
          fun y hy => hEq ⟨subset_closure hy.1,hy.2⟩⟩
    exact hGerm.fderiv_eq
  intro x hx
  apply hClosed.closure_subset_iff.mpr hInner
  have hh : x∈closure (V∩Ω) := hV.inter_closure ⟨hx.2,hx.1⟩
  simpa only [inter_comm V Ω] using hh

theorem actual_geodesic_sprays_eq_on_closed_interior_of_metric_agreement
    {n : ℕ} (Ω V : Set (X n)) (hΩ : IsOpen Ω) (hV : IsOpen V)
    (g G : MetricField n) (hg : SmoothMetric univ g) (hG : SmoothMetric univ G)
    (hEq : EqOn g G (closure Ω∩V)) :
    ∀ q : GeodesicPhase n,q.2.1∈closure Ω∩V →
      geodesicSpray (fun _ => g) q=geodesicSpray (fun _ => G) q := by
  have hD (i j : Fin n) :
      EqOn (fderiv ℝ (fun x => g x i j))
        (fderiv ℝ (fun x => G x i j)) (closure Ω∩V) :=
    actual_fderiv_eq_on_closed_interior_of_smooth_agreement Ω V hΩ hV
      (fun x => g x i j) (fun x => G x i j)
      (contDiffOn_univ.mp (hg.1 i j)) (contDiffOn_univ.mp (hG.1 i j))
      (fun x hx => congrArg (fun A => A i j) (hEq hx))
  intro q hq
  have hMetric := hEq hq
  have hChristoffel (k i j : Fin n) :
      christoffel g q.2.1 k i j=christoffel G q.2.1 k i j := by
    simp only [christoffel,coordDeriv,hMetric,hD _ _ hq]
  simp only [geodesicSpray,connection,hChristoffel]

end WeightedCalderon.GreenSource
