module

public import LocalBoundaryCauchy

/-!
# Actual conormal Cauchy uniqueness at a flat local boundary face

Zero boundary value gives true tangential derivative vanishing. Positive
definiteness then converts the actual density-weighted conormal flux to
the true normal derivative, and the proved local Cauchy theorem applies.
No conormal-to-normal or boundary-uniqueness certificate is assumed.
Author: Codex AI. The tangential curve proof adapts
OpenAICalderon's private coordDeriv_tangential_eqOn_zero in CauchyNormalJets
at the recorded immutable commit, retaining BSD-3-Clause attribution, and
localizes its smoothness hypothesis. Other calculus uses pinned Mathlib.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem coordDeriv_tangential_zero_of_local (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (u : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U) (i j : Fin n) (hji : j ≠ i)
    (h0 : EqOn u 0 (CalderonPatch.boundaryFace U i)) :
    EqOn (CalderonN.coordDeriv j u) 0 (CalderonPatch.boundaryFace U i) := by
  intro x hx
  let c : ℝ → CalderonN.X n := fun t ↦ x + t • CalderonN.axis j
  have hc : HasDerivAt c (CalderonN.axis j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (CalderonN.axis j)).const_add x
  have hc0 : c 0 = x := by simp [c]
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
    hc.continuousAt.eventually_mem (hc0.symm ▸ hU.mem_nhds hx.1)
  have hZero : (fun t ↦ u (c t)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [hNear] with t ht
    apply h0
    refine ⟨ht,?_⟩
    change (x+t • CalderonN.axis j) i = 0
    have hx0 : x i = 0 := hx.2
    simp [CalderonN.axis,hji,hx0]
  have huD : DifferentiableAt ℝ u (c 0) :=
    hc0.symm ▸ (hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx.1)
  have hd := huD.hasFDerivAt.comp_hasDerivAt 0 hc
  have hd0 := (hd.congr_of_eventuallyEq hZero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact hc0 ▸ hd0

theorem coordDeriv_normal_zero_of_conormal (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (u : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U) (i : Fin n)
    (h0 : EqOn u 0 (CalderonPatch.boundaryFace U i))
    (hFlux : EqOn (fun x ↦ CalderonN.divergenceFlux g u x i) 0 (CalderonPatch.boundaryFace U i)) :
    EqOn (CalderonN.coordDeriv i u) 0 (CalderonPatch.boundaryFace U i) := by
  intro x hx
  have hflux : CalderonN.divergenceFlux g u x i =
      CalderonN.divergenceCoeff g x i i * CalderonN.coordDeriv i u x := by
    unfold CalderonN.divergenceFlux
    apply Finset.sum_eq_single i
    · intro j hj hji
      rw [coordDeriv_tangential_zero_of_local U hU u hu i j hji h0 hx]
      exact mul_zero _
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hdiag : 0 < CalderonN.divergenceCoeff g x i i :=
    mul_pos (Real.sqrt_pos.mpr (hg.2 x hx.1).det_pos) (hg.2 x hx.1).inv.diag_pos
  have hz : CalderonN.divergenceCoeff g x i i * CalderonN.coordDeriv i u x = 0 :=
    hflux.symm.trans (hFlux hx)
  exact (mul_eq_zero.mp hz).resolve_left hdiag.ne'

theorem laplace_eq_zero_near_flat_conormal_cauchy (U : Set (CalderonN.X n)) (hU : IsOpen U)
    (g : CalderonN.MetricField n) (hg : CalderonN.SmoothMetric U g)
    (u : CalderonN.X n → ℝ) (hu : ContDiffOn ℝ ∞ u U) (i : Fin n)
    (hH : EqOn (CalderonN.laplace g u) 0 (U ∩ {x | 0 < x i}))
    (h0 : EqOn u 0 (CalderonPatch.boundaryFace U i))
    (hFlux : EqOn (fun x ↦ CalderonN.divergenceFlux g u x i) 0 (CalderonPatch.boundaryFace U i))
    (P : CalderonN.X n) (hP : P ∈ U) (hPi : P i = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball P r ⊆ U ∧ EqOn u 0 (Metric.ball P r ∩ {x | 0 < x i}) :=
  laplace_eq_zero_near_flat_boundary_cauchy U hU g hg u hu i hH h0
    (coordDeriv_normal_zero_of_conormal U hU g hg u hu i h0 hFlux) P hP hPi

end WeightedCalderon.ConductivityMetric
