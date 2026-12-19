module

public import FlatConormalCauchy
public import Proof.CalderonN.HarmonicL2Space

/-!
# Actual matching from local flat-boundary Cauchy data

Two genuine smooth solutions of the same actual metric equation with equal
values and actual density-weighted conormal flux agree near the boundary
point on the interior side. Linearity and the conormal-to-normal step are
proved, rather than supplied as matching or Cauchy certificates. This is a
flat local chart result; the physical curved-chart realization is separate.
Author: Codex AI. Reuses the recorded actual Cauchy
and scalar unique-continuation proof, and pinned Mathlib calculus.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Set
open scoped ContDiff

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem divergenceFlux_sub_on (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (u v : CalderonN.X n → ℝ)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (i : Fin n) :
    EqOn (fun x ↦ CalderonN.divergenceFlux g (u-v) x i)
      (fun x ↦ CalderonN.divergenceFlux g u x i - CalderonN.divergenceFlux g v x i) U := by
  intro x hx
  have hud := (hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hvd := (hv.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  unfold CalderonN.divergenceFlux
  dsimp only
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  unfold CalderonN.coordDeriv
  rw [fderiv_sub hud hvd]
  simp only [sub_apply,mul_sub]

set_option maxHeartbeats 1500000 in
theorem laplace_eqOn_near_flat_conormal_cauchy (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (u v : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (i : Fin n)
    (hHu : EqOn (CalderonN.laplace g u) 0 (U ∩ {x | 0 < x i}))
    (hHv : EqOn (CalderonN.laplace g v) 0 (U ∩ {x | 0 < x i}))
    (h0 : EqOn u v (CalderonPatch.boundaryFace U i))
    (hFlux : EqOn (fun x ↦ CalderonN.divergenceFlux g u x i)
      (fun x ↦ CalderonN.divergenceFlux g v x i) (CalderonPatch.boundaryFace U i))
    (P : CalderonN.X n) (hP : P ∈ U) (hPi : P i = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn u v (Metric.ball P r ∩ {x | 0 < x i}) := by
  let Up : Set (CalderonN.X n) := U ∩ {x | 0 < x i}
  have hUp : IsOpen Up := hU.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
  have hUu : CalderonN.Harmonic Up g u := ⟨hu.mono inter_subset_left,hHu⟩
  have hUv : CalderonN.Harmonic Up g v := ⟨hv.mono inter_subset_left,hHv⟩
  have hDiff := CalderonN.Harmonic.sub hUp hUu hUv
  have hz0 : EqOn (u-v) 0 (CalderonPatch.boundaryFace U i) :=
    fun _ hx ↦ sub_eq_zero.mpr (h0 hx)
  have hzFlux : EqOn (fun x ↦ CalderonN.divergenceFlux g (u-v) x i) 0
      (CalderonPatch.boundaryFace U i) := by
    intro x hx
    exact (divergenceFlux_sub_on U hU g u v hu hv i hx.1).trans (sub_eq_zero.mpr (hFlux hx))
  obtain ⟨r,hr,hBU,hz⟩ := laplace_eq_zero_near_flat_conormal_cauchy U hU g hg
    (u-v) (hu.sub hv) i hDiff.2 hz0 hzFlux P hP hPi
  exact ⟨r,hr,hBU,fun _ hx ↦ sub_eq_zero.mp (hz hx)⟩

end WeightedCalderon.ConductivityMetric
