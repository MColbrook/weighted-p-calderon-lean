module

public import SuperquadraticGradientRepresentation

/-! The canonical local scalar representatives satisfy the literal
original tensor pairing on every genuine compact smooth test supported
in their regular observation window. Integrability is derived from
actual L2 weighted fields, including across critical points elsewhere.
The actual source variational condition therefore implies the genuine
local inhomogeneous divergence equation. It is not a PDE premise or
an assumed reconstruction identity. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem form_pairing_regular_test
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : (M).toSubmodule) (φ : SmoothTest D.carrier)
    (hsupport : tsupport (φ : Space (m + 1) → ℝ) ⊆ V) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z) x),
      gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ) (domainMeasure D.carrier) ∧
      ⟪z,e φ⟫_ℝ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z) x),
        gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by
  have hlocal := representative_weighted_gradient D C hp hC γ a hγm hγnonneg hγC ha V hV I hi z
  have hz : ∀ᵐ x ∂domainMeasure D.carrier, x ∈ V →
      tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z) x) = z.val x := by
    apply (ae_restrict_iff' hV.measurableSet).mp
    simpa only [domainMeasure, Measure.restrict_restrict hV.measurableSet, inter_comm] using! hlocal
  have hpair : (fun x => ⟪z.val x,(e φ).val x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I z) x),
        gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ := by
    filter_upwards [hz, coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ,
      hγnonneg] with x hzx hφ hγx
    rw [hφ]
    by_cases hxV : x ∈ V
    · rw [← hzx hxV, tensorSqrt_inner p (γ x) (by linarith) hγx,
        fluxDerivative_symmetric, real_inner_comm]
    · have hgrad : gradient (φ : Space (m + 1) → ℝ) x = 0 := by
        have hs : x ∉ tsupport (φ : Space (m + 1) → ℝ) := fun hs => hxV (hsupport hs)
        simp only [gradient, fderiv_of_notMem_tsupport ℝ hs, map_zero]
      rw [hgrad, map_zero, inner_zero_right, inner_zero_right]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) z.val (e φ).val).congr hpair, ?_⟩
  change ⟪z.val,(e φ).val⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae hpair

 theorem source_equation_regular_test
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (F : Lp ℝ 2 (domainMeasure D.carrier)) (r : (M).toSubmodule)
    (hr : ∀ ψ : SmoothTest D.carrier,
      ⟪r,e ψ⟫_ℝ = ∫ x, F x * ψ x ∂domainMeasure D.carrier)
    (φ : SmoothTest D.carrier) (hsupport : tsupport (φ : Space (m + 1) → ℝ) ⊆ V) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I r) x),
      gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ) (domainMeasure D.carrier) ∧
      Integrable (fun x => F x * φ x) (domainMeasure D.carrier) ∧
        (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (I r) x),
          gradient (φ : Space (m + 1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
          ∫ x, F x * φ x ∂domainMeasure D.carrier := by
  obtain ⟨hint,heq⟩ := form_pairing_regular_test D C hp hC γ a hγm hγnonneg hγC ha V hV I hi r φ hsupport
  letI : IsFiniteMeasure (domainMeasure D.carrier) := D.domainMeasure_finite
  have hm : MemLp (φ : Space (m + 1) → ℝ) 2 (domainMeasure D.carrier) :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let Φ := hm.toLp (φ : Space (m + 1) → ℝ)
  have hsrc : Integrable (fun x => F x * φ x) (domainMeasure D.carrier) := by
    apply (L2.integrable_inner (𝕜 := ℝ) F Φ).congr
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  exact ⟨hint,hsrc,heq.symm.trans (hr φ)⟩

end WeightedCalderon.SuperquadraticSource

end
