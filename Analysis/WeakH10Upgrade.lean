module

public import WeakTraceUpgrade

/-!
# Actual H1-zero-boundary upgrade from square-integrable weak gradients

On an actual bounded C1 extension domain, a genuine zero-trace W1p field
whose actual weak gradient lies in L2 has actual L2 values and genuine
zero trace in W12. The proof uses explicit bounded smooth truncations,
the actual weak chain rule, exponent compatibility of physical traces,
bounded-domain Poincare at exponent two, and Fatou's lemma.

No value-L2, trace-upgrade, truncation-chain-rule or Poincare conclusion is
postulated as a field. In the singular p-Laplace application, a separate
theorem must supply the actual gradient-L2 premise; this theorem does not
prove a nonlinear gradient regularity estimate.

Reused foundations and their immutable pins are documented in
WeakTraceUpgrade. Author of this new proof: Codex AI agent
Codex AI. This is authored work, not an independent review.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Sobolev
open SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1

variable {m : ℕ} {Ω : TopologicalSpace.Opens (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) (Ω : Set (Space (m + 1)))]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space (m + 1))))]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual square-integrability of the weak gradient upgrades both the
Sobolev value and the genuine zero trace; the value-L2 premise is derived. -/
theorem memW12_hasZeroTrace_of_gradient_memLp_two
    (hp2 : p ≤ 2) (hΩb : Bornology.IsBounded (Ω : Set (Space (m + 1))))
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p Ω p u g) (hz : HasZeroTrace Ω p u g)
    (hg : MemLp g (ENNReal.ofReal (2 : ℝ)) (domainMeasure Ω)) :
    MemW1p Ω 2 u g ∧ HasZeroTrace Ω 2 u g := by
  let U : Wkp0SpaceOn (m + 1) 1 (ENNReal.ofReal p) (Ω : Set (Space (m + 1))) :=
    ⟨hu.toAtlasSobolev, (hasZeroTrace_iff_atlasW0 hu).mp hz⟩
  have hUvalue : atlasValue U.val =ᵐ[domainMeasure Ω] u := hu.toAtlasSobolev_value_ae
  have hUgradient : atlasGradient U.val =ᵐ[domainMeasure Ω] g :=
    hu.toAtlasSobolev_gradient_ae
  have hgU : MemLp (atlasGradient U.val) 2 (domainMeasure Ω) := by
    have h : MemLp g 2 (domainMeasure Ω) := by
      simpa only [ENNReal.ofReal_ofNat] using hg
    change eLpNorm (atlasGradient U.val) 2 (domainMeasure Ω) < ∞
    rw [eLpNorm_congr_ae hUgradient]
    exact h
  let G : Lp (Space (m + 1)) 2 (domainMeasure Ω) := hgU.toLp (atlasGradient U.val)
  have hG : (G : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure Ω]
      atlasGradient U.val := MemLp.coeFn_toLp hgU
  obtain ⟨C, hC⟩ := exists_poincare_two_value_bound (Ω := Ω) hΩb
  have hbound : ∀ k, eLpNorm (fun x ↦ BoundedTruncation.value k (u x)) 2
      (domainMeasure Ω) ≤ ENNReal.ofReal ((C : ℝ) * (m + 1) * ‖G‖) := by
    intro k
    have htkp := atlasSobolev_memW1p (boundedTruncation U k).val
    have htzp : HasZeroTrace Ω p (atlasValue (boundedTruncation U k).val)
        (atlasGradient (boundedTruncation U k).val) := by
      apply (hasZeroTrace_iff_atlasW0 htkp).mpr
      rw [atlasSobolev_roundTrip]
      exact (boundedTruncation U k).property
    have htk2 := boundedTruncation_memW12 U
      (by simpa only [ENNReal.ofReal_ofNat] using hgU) k
    have htz2 := hasZeroTrace_of_higher_integrability
      (ENNReal.ofReal_le_ofReal hp2) htkp htk2 htzp
    have hgradBound : ∀ᵐ x ∂domainMeasure Ω,
        ‖atlasGradient (boundedTruncation U k).val x‖ ≤ ‖G x‖ := by
      filter_upwards [boundedTruncation_gradient_ae U k, hG] with x hx hGx
      rw [hx, norm_smul, Real.norm_eq_abs, hGx]
      exact mul_le_of_le_one_left (norm_nonneg _) (BoundedTruncation.abs_slope_le_one k _)
    have hP := hC htk2 htz2 G hgradBound
    have hvalues : atlasValue (boundedTruncation U k).val =ᵐ[domainMeasure Ω]
        fun x ↦ BoundedTruncation.value k (u x) := by
      filter_upwards [boundedTruncation_value_ae U k, hUvalue] with x hx hux
      rw [hx, hux]
    rwa [eLpNorm_congr_ae hvalues] at hP
  have huL2 : MemLp u 2 (domainMeasure Ω) :=
    BoundedTruncation.memLp_two_of_truncations_bound hu.value_memLp.aestronglyMeasurable
      (ENNReal.ofReal ((C : ℝ) * (m + 1) * ‖G‖)) ENNReal.ofReal_lt_top hbound
  have hu2 : MemW1p Ω 2 u g :=
    ⟨by simpa only [ENNReal.ofReal_ofNat] using huL2, hg, hu.weakGradient⟩
  exact ⟨hu2, hasZeroTrace_of_higher_integrability (ENNReal.ofReal_le_ofReal hp2) hu hu2 hz⟩

/-- The higher-integrability result is membership in the literal actual
Hilbert H1-zero-boundary graph, with the original function represented a.e. -/
theorem exists_H10_of_gradient_memLp_two
    (hp2 : p ≤ 2) (hΩb : Bornology.IsBounded (Ω : Set (Space (m + 1))))
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p Ω p u g) (hz : HasZeroTrace Ω p u g)
    (hg : MemLp g (ENNReal.ofReal (2 : ℝ)) (domainMeasure Ω)) :
    ∃ V : H¹₀((Ω : Set (Space (m + 1)))),
      (wkpCoordinateCLM (baseIndex (m + 1) 1) V.val : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure Ω] u := by
  obtain ⟨hu2, hz2⟩ := memW12_hasZeroTrace_of_gradient_memLp_two hp2 hΩb hu hz hg
  refine ⟨⟨domainW1pTwoEquivH1 hu2.toAtlasSobolev,
    (domainW1pTwoEquivH1_mem_H10_iff hu2.toAtlasSobolev).mpr
      ((hasZeroTrace_iff_atlasW0 hu2).mp hz2)⟩, ?_⟩
  rw [domainW1pTwoEquivH1_coordinate]
  exact hu2.toAtlasSobolev_value_ae

end WeightedCalderon.WeakProblem
