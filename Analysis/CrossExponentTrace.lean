module

public import GeometricTrace
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ExponentRestriction
public import Mathlib

/-!
# Actual compatibility of physical traces at different finite exponents

The proof uses the same genuine smooth approximations in both Sobolev norms.
Their physical boundary values agree pointwise. Two norm limits of these
values, even at different exponents, therefore agree almost everywhere.
No cross-exponent trace identity is assumed as a field or an axiom.

Foundations: Mathlib convergence in measure (Remy Degenne and Kexing Ying,
Apache-2.0), and PDEAtlas's actual density, finite-exponent trace and exponent
restriction proofs (PDEAtlas Team, Apache-2.0; immutable source commit
5667695a5658fd715b2b0066e961f33fe056b258, rechecked in Lean 4.35.0).
Author of the new bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CrossExponentTrace

open Filter MeasureTheory Set
open scoped ENNReal Topology Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem (Space)

/-- Limits in two actual Lp spaces agree as measurable functions when every
pair of approximating representatives agrees almost everywhere. -/
theorem ae_eq_of_tendsto_Lp
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P Q : ℝ≥0∞} [Fact (1 ≤ P)] [Fact (1 ≤ Q)]
    {f : ℕ → Lp ℝ P μ} {g : ℕ → Lp ℝ Q μ}
    {F : Lp ℝ P μ} {G : Lp ℝ Q μ}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (heq : ∀ k, (f k : α → ℝ) =ᵐ[μ] (g k : α → ℝ)) :
    (F : α → ℝ) =ᵐ[μ] (G : α → ℝ) := by
  obtain ⟨i, hi, hFi⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨j, hj, hGj⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hseq : ∀ᵐ x ∂μ, ∀ k, (f (i (j k))) x = (g (i (j k))) x :=
    ae_all_iff.mpr (fun k ↦ heq (i (j k)))
  filter_upwards [hFi, hGj, hseq] with x hxF hxG hxEq
  exact tendsto_nhds_unique
    ((hxF.comp hj.tendsto_atTop).congr (fun k ↦ hxEq k)) hxG

variable {m : ℕ} {Ω : Set (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) Ω]
    [IsFiniteMeasure (SobolevSpace.domainMeasure (m + 1) Ω)]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- Restriction of the exponent preserves the very same actual smooth field,
including every weak derivative coordinate. -/
theorem lowerExponent_globalTest
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    lowerExponentOfFiniteMeasureCLM hpq
        (globalTestFunctionToDomainW1pLinear (Ω := Ω) (ENNReal.ofReal q) φ) =
      globalTestFunctionToDomainW1pLinear (Ω := Ω) (ENNReal.ofReal p) φ := by
  simp only [lowerExponentOfFiniteMeasureCLM_apply,
    globalTestFunctionToDomainW1pLinear_eq_mk]
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  filter_upwards [lowerExponentOfFiniteMeasure_apply_ae hpq
    (mkWkpSpaceOnOfContDiff (p := ENNReal.ofReal q) (Ω := Ω)
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport) a,
    mkWkpSpaceOnOfContDiff_apply_ae (p := ENNReal.ofReal q) (Ω := Ω)
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport a,
    mkWkpSpaceOnOfContDiff_apply_ae (p := ENNReal.ofReal p) (Ω := Ω)
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport a] with x hx hq hp
  exact hx.trans (hq.trans hp.symm)

/-- Actual physical traces computed at different finite exponents agree as
functions almost everywhere. The trace compatibility is proved from actual
smooth density, actual exponent restriction and actual trace continuity. -/
theorem traceLp_lowerExponent_ae
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (U : WkpSpaceOn (m + 1) 1 (ENNReal.ofReal q) Ω) :
    (traceLp p (lowerExponentOfFiniteMeasureCLM hpq U) : Space (m + 1) → ℝ)
      =ᵐ[SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure Ω]
        (traceLp q U : Space (m + 1) → ℝ) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_globalTestFunctionToDomainW1pLinear
      (Ω := Ω) (ENNReal.ofReal q) ENNReal.ofReal_ne_top) U)
  choose φ hφEq using hu
  have hφ : Tendsto
      (fun k ↦ globalTestFunctionToDomainW1pLinear (Ω := Ω) (ENNReal.ofReal q) (φ k))
      atTop (𝓝 U) := by
    convert ht using 1
    funext k
    exact hφEq k
  have hlower : Tendsto
      (fun k ↦ globalTestFunctionToDomainW1pLinear (Ω := Ω) (ENNReal.ofReal p) (φ k))
      atTop (𝓝 (lowerExponentOfFiniteMeasureCLM hpq U)) := by
    simpa only [Function.comp_def, lowerExponent_globalTest hpq] using
      ((lowerExponentOfFiniteMeasureCLM hpq).continuous.tendsto U).comp hφ
  have hpTrace := ((traceLp (Ω := Ω) p).continuous.tendsto _).comp hlower
  have hqTrace := ((traceLp (Ω := Ω) q).continuous.tendsto U).comp hφ
  apply ae_eq_of_tendsto_Lp hpTrace hqTrace
  intro k
  simp only [Function.comp_apply, traceLp_classical]
  exact (globalTestFunctionBoundaryLpLinear_apply_ae (Ω := Ω) (ENNReal.ofReal p) (φ k)).trans
    (globalTestFunctionBoundaryLpLinear_apply_ae (Ω := Ω) (ENNReal.ofReal q) (φ k)).symm

/-- Zero trace at a lower exponent implies zero trace at the higher exponent
for an actual higher-exponent Sobolev field. No assumed exponent bridge remains. -/
theorem traceLp_eq_zero_of_lowerExponent
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (U : WkpSpaceOn (m + 1) 1 (ENNReal.ofReal q) Ω)
    (hzero : traceLp p (lowerExponentOfFiniteMeasureCLM hpq U) = 0) :
    traceLp q U = 0 := by
  apply Lp.ext
  have h := (traceLp_lowerExponent_ae hpq U).symm
  rw [hzero] at h
  exact h

/-- Actual membership in the supported smooth-core closure is independent of
the exponent once the field has the higher Sobolev integrability. -/
theorem mem_Wkp0_of_lowerExponent
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (U : WkpSpaceOn (m + 1) 1 (ENNReal.ofReal q) Ω)
    (hzero : lowerExponentOfFiniteMeasureCLM hpq U ∈
      (wkp0SubmoduleOn (n := m + 1) (k := 1) (p := ENNReal.ofReal p)
        (Ω := Ω)).toSubmodule) :
    U ∈ (wkp0SubmoduleOn (n := m + 1) (k := 1) (p := ENNReal.ofReal q)
      (Ω := Ω)).toSubmodule := by
  apply (SobolevSpace.Trace.C1.traceLp_eq_zero_iff_mem_Wkp0 q U).mp
  exact traceLp_eq_zero_of_lowerExponent hpq U
    ((SobolevSpace.Trace.C1.traceLp_eq_zero_iff_mem_Wkp0 p _).mpr hzero)

end WeightedCalderon.CrossExponentTrace
