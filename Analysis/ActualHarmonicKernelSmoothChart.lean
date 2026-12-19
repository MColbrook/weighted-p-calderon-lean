module
public import NativeGreenHarmonicKernel
public import HarmonicFamilyCoordinates
/-! Actual off-diagonal harmonic equations transport under a genuine smooth
local chart in BOTH variables. The removed pole and nonzero Jacobian are
derived from the true inverse germs; no harmonic or coordinate certificate
is supplied for the transported kernel.
Codex AI; actual smooth local chart derivative,
Calderon metric/Laplace covariance and native harmonic-kernel proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter TopologicalSpace CalderonN
open WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem actual_harmonic_smooth_chart_pole_pullback
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (g : MetricField (m+1)) (hg : SmoothMetric e.source g)
    (y : Y) (hy : y∈e.target) (u : Y→ℝ)
    (hu : Harmonic (e.source\{e.symm y}) g u) :
    Harmonic (e.target\{y}) (pullbackMetric g e.symm) (u ∘ e.symm) := by
  have hSource : IsOpen (e.source\{e.symm y}) :=
    e.open_source.sdiff isClosed_singleton
  have hTarget : IsOpen (e.target\{y}) :=
    e.open_target.sdiff isClosed_singleton
  have hgSource : SmoothMetric (e.source\{e.symm y}) g :=
    ⟨fun i j => (hg.1 i j).mono sdiff_subset,fun x hx => hg.2 x hx.1⟩
  have hMap : MapsTo e.symm (e.target\{y}) (e.source\{e.symm y}) := by
    intro x hx
    refine ⟨e.map_target hx.1,?_⟩
    intro hxy
    have heq : x=y := e.symm.injOn hx.1 hy (mem_singleton_iff.mp hxy)
    exact hx.2 (mem_singleton_iff.mpr heq)
  have hJac : ∀ x∈e.target\{y},(coordinateJacobian e.symm x).det≠0 :=
    fun x hx => coordinateJacobian_det_ne_zero
      (fderiv_bijective_of_smooth_local_chart hes he hx.1)
  exact harmonic_pullback_of_contDiffOn hSource hTarget g hgSource e.symm
    (hes.mono sdiff_subset) hMap hJac u hu

theorem OffDiagonalHarmonicKernel.actual_smooth_chart_pullback
    (e : OpenPartialHomeomorph Y Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (g : MetricField (m+1)) (hg : SmoothMetric e.source g)
    (H : Y×Y→ℝ) (hH : OffDiagonalHarmonicKernel e.source g H) :
    OffDiagonalHarmonicKernel e.target (pullbackMetric g e.symm)
      (fun z => H (e.symm z.1,e.symm z.2)) := by
  have hMap : MapsTo (Prod.map (e.symm : Y→Y) (e.symm : Y→Y))
      (OffDiagonal e.target) (OffDiagonal e.source) := by
    intro z hz
    exact ⟨e.map_target hz.1,e.map_target hz.2.1,
      fun heq => hz.2.2 (e.symm.injOn hz.1 hz.2.1 heq)⟩
  refine ⟨?_,?_,?_⟩
  · exact hH.1.comp ((hes.prodMap hes).mono
      (fun z hz => ⟨hz.1,hz.2.1⟩)) hMap
  · intro y hy
    exact actual_harmonic_smooth_chart_pole_pullback e he hes g hg y hy
      (fun x => H (x,e.symm y)) (hH.2.1 (e.symm y) (e.map_target hy))
  · intro x hx
    exact actual_harmonic_smooth_chart_pole_pullback e he hes g hg x hx
      (fun y => H (e.symm x,y)) (hH.2.2 (e.symm x) (e.map_target hx))

end WeightedCalderon.GreenSource
