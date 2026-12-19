module

public import NumeralContext
public import Proof.CalderonN.MetricPullback
public import Proof.CalderonN.GreenWeak
public import PDE.Analysis.Calculus.LocalExtension

/-!
# Metric Laplacian covariance for genuinely local smooth coordinate maps

The existing global smooth pullback theorem is localized using an actual
compactly supported representative of the coordinate-map germ. Both its
value and its true Frechet derivative germs are retained. The map is allowed
to be arbitrary outside its open smoothness region; no global diffeomorphism
or regularity witness is assumed. Author: Codex AI.
Reuses the attributed OpenAICalderon pullback/locality proofs and PDEAtlas's
Apache-2.0 smooth germ extension, rechecked in the pinned toolchain.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem laplace_congr_germs (g k : CalderonN.MetricField n)
    (f v : CalderonN.X n → ℝ) (x : CalderonN.X n)
    (hg : g =ᶠ[𝓝 x] k) (hf : f =ᶠ[𝓝 x] v) :
    CalderonN.laplace g f x = CalderonN.laplace k v x := by
  obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp (hg.and hf)
  exact CalderonN.laplace_congrOn hWo (fun y hy ↦ (hW y hy).1) (fun y hy ↦ (hW y hy).2) hxW

theorem pullbackMetric_germ (g : CalderonN.MetricField n)
    (F G : CalderonN.X n → CalderonN.X n) (x : CalderonN.X n)
    (hFG : F =ᶠ[𝓝 x] G) :
    CalderonN.pullbackMetric g F =ᶠ[𝓝 x] CalderonN.pullbackMetric g G := by
  have hD : fderiv ℝ F =ᶠ[𝓝 x] fderiv ℝ G :=
    hFG.eventuallyEq_nhds.mono (fun y hy ↦ hy.fderiv_eq)
  filter_upwards [hFG,hD] with y hy hDy
  simp only [CalderonN.pullbackMetric, CalderonN.coordinateJacobian, hy, hDy]

set_option maxHeartbeats 1500000 in
theorem laplace_pullbackMetric_of_contDiffOn {U V : Set (CalderonN.X n)}
    (hU : IsOpen U) (hV : IsOpen V) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric U g) (F : CalderonN.X n → CalderonN.X n)
    (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    (u : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (x : CalderonN.X n) (hx : x ∈ V) (hJ : (CalderonN.coordinateJacobian F x).det ≠ 0) :
    CalderonN.laplace (CalderonN.pullbackMetric g F) (u ∘ F) x = CalderonN.laplace g u (F x) := by
  have hF' : ContDiffOn ℝ (⊤ : ℕ∞) F V := hF
  obtain ⟨G,hG,_,hFG⟩ := hF'.exists_contDiff_compactSupport_eventuallyEq hV hx
  have hxG : G x ∈ U := by rw [← hFG.eq_of_nhds]; exact hMap hx
  have hJG : (CalderonN.coordinateJacobian G x).det ≠ 0 := by
    change (CalderonN.coordinateMatrix (fderiv ℝ G x)).det ≠ 0
    rw [← hFG.fderiv_eq]
    exact hJ
  have hUF : (u ∘ F) =ᶠ[𝓝 x] (u ∘ G) := hFG.mono (fun y hy ↦ congrArg u hy)
  calc
    _ = CalderonN.laplace (CalderonN.pullbackMetric g G) (u ∘ G) x :=
      laplace_congr_germs _ _ _ _ x (pullbackMetric_germ g F G x hFG) hUF
    _ = CalderonN.laplace g u (G x) := CalderonN.laplace_pullbackMetric hU hg hG hu hxG hJG
    _ = _ := congrArg (fun y ↦ CalderonN.laplace g u y) hFG.eq_of_nhds.symm

theorem harmonic_pullback_of_contDiffOn {U V : Set (CalderonN.X n)}
    (hU : IsOpen U) (hV : IsOpen V) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric U g) (F : CalderonN.X n → CalderonN.X n)
    (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    (hJ : ∀ x ∈ V, (CalderonN.coordinateJacobian F x).det ≠ 0)
    (u : CalderonN.X n → ℝ) (hu : CalderonN.Harmonic U g u) :
    CalderonN.Harmonic V (CalderonN.pullbackMetric g F) (u ∘ F) := by
  refine ⟨hu.1.comp hF hMap, fun x hx ↦ ?_⟩
  exact (laplace_pullbackMetric_of_contDiffOn hU hV g hg F hF hMap u hu.1 x hx (hJ x hx)).trans
    (hu.2 _ (hMap hx))

end WeightedCalderon.ConductivityMetric
