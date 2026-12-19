module

public import WeightedDirichletGraph
public import EllipticPdes.Sobolev.WeakDeriv

/-!
# Actual distributional derivatives of the all-p zero-trace graph

The upstream graph is a genuine closure of genuine smooth test graphs. This
module identifies its derivative component by actual integration by parts.
For each fixed actual test and direction, the two IBP integrals define a
bounded linear functional on the actual graph using Mathlib's Lp Holder
pairing. Its kernel is closed. Classical integration by parts puts every
genuine test graph in that kernel, and hence the actual closure lies in it.

No weak derivative, Sobolev equivalence, density theorem or PDE solution is
postulated. Mathlib's actual Lp pairing and the compatible EllipticPDE weak
derivative integration-by-parts theorem are reused with Apache-2.0 attribution.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.GraphDistribution

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

def dualExponent (P : ℝ≥0∞) : ℝ≥0∞ := (1 - P⁻¹)⁻¹

theorem holder_dualExponent {P : ℝ≥0∞} (hP : 1 ≤ P) :
    ENNReal.HolderConjugate P (dualExponent P) := by
  apply ENNReal.holderConjugate_iff.mpr
  simp only [dualExponent, inv_inv]
  exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hP)

section ScalarPair

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {P Q : ℝ≥0∞} [ENNReal.HolderConjugate P Q] [Fact (1 ≤ P)] [Fact (1 ≤ Q)]

/-- The actual continuous scalar Holder pairing with a fixed actual test. -/
def scalarTestPair (a : α → ℝ) (ha : MemLp a Q ν) : Lp ℝ P ν →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P Q).flip (ha.toLp a)

theorem scalarTestPair_apply (a : α → ℝ) (ha : MemLp a Q ν) (F : Lp ℝ P ν) :
    scalarTestPair a ha F = ∫ x, F x * a x ∂ν := by
  rw [scalarTestPair, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem scalarTestPair_integrable (a : α → ℝ) (ha : MemLp a Q ν) (F : Lp ℝ P ν) :
    Integrable (fun x => F x * a x) ν := by
  have h : MemLp (fun x => F x * a x) 1 ν := (Lp.memLp F).mul ha
  exact memLp_one_iff_integrable.mp h

end ScalarPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : TopologicalSpace.Opens E}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

abbrev SmoothTest (Ω : TopologicalSpace.Opens E) := TestFunction Ω ℝ (⊤ : ℕ∞)

theorem test_memLp (φ : SmoothTest Ω) (Q : ℝ≥0∞) :
    MemLp (φ : E → ℝ) Q (μ.restrict (Ω : Set E)) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem test_fderiv_memLp (φ : SmoothTest Ω) (v : E) (Q : ℝ≥0∞) :
    MemLp (fun x => fderiv ℝ (φ : E → ℝ) x v) Q (μ.restrict (Ω : Set E)) := by
  have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  exact ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp))

/-- Evaluation of the derivative class in one actual direction. -/
def derivativeApply (v : E) :
    Lp (StrongDual ℝ E) (ENNReal.ofReal p) (μ.restrict (Ω : Set E)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (μ.restrict (Ω : Set E)) :=
  (ContinuousLinearMap.apply ℝ ℝ v).compLpL (ENNReal.ofReal p) (μ.restrict (Ω : Set E))

theorem coeFn_derivativeApply (v : E)
    (G : Lp (StrongDual ℝ E) (ENNReal.ofReal p) (μ.restrict (Ω : Set E))) :
    derivativeApply v G =ᵐ[μ.restrict (Ω : Set E)] fun x => G x v :=
  ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.apply ℝ ℝ v) G

/-- The exact bounded linear IBP functional on the actual graph. -/
def ibpFunctional (hp : 1 < p) (φ : SmoothTest Ω) (v : E) :
    W1pGraph (ENNReal.ofReal p) μ (Ω : Set E) →L[ℝ] ℝ := by
  let P := ENNReal.ofReal p
  let Q := dualExponent P
  have hP : 1 ≤ P := by
    dsimp [P]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  letI : ENNReal.HolderConjugate P Q := holder_dualExponent hP
  letI : Fact (1 ≤ Q) := ⟨ENNReal.HolderConjugate.one_le Q P⟩
  exact (scalarTestPair (fun x => fderiv ℝ (φ : E → ℝ) x v)
      (test_fderiv_memLp (μ := μ) φ v Q)).comp
        (W1pGraph.fnL (p := ENNReal.ofReal p) (μ := μ) (Ω := (Ω : Set E))) +
    (scalarTestPair (φ : E → ℝ) (test_memLp (μ := μ) φ Q)).comp
      ((derivativeApply (p := p) (μ := μ) (Ω := Ω) v).comp
        (W1pGraph.gradL (p := ENNReal.ofReal p) (μ := μ) (Ω := (Ω : Set E))))

theorem ibpFunctional_apply (hp : 1 < p) (φ : SmoothTest Ω) (v : E)
    (U : W1pGraph (ENNReal.ofReal p) μ (Ω : Set E)) :
    ibpFunctional hp φ v U =
      (∫ x, W1pGraph.fnL U x * fderiv ℝ (φ : E → ℝ) x v ∂μ.restrict (Ω : Set E)) +
      ∫ x, W1pGraph.gradL U x v * φ x ∂μ.restrict (Ω : Set E) := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (dualExponent (ENNReal.ofReal p)) :=
    holder_dualExponent (Fact.out : 1 ≤ ENNReal.ofReal p)
  letI : Fact (1 ≤ dualExponent (ENNReal.ofReal p)) :=
    ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal p)⟩
  rw [ibpFunctional, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, scalarTestPair_apply, scalarTestPair_apply]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [coeFn_derivativeApply (μ := μ) (Ω := Ω) v (W1pGraph.gradL U)] with x hx
  rw [hx]

/-- Both actual IBP products are genuinely integrable by Holder, so the
identity cannot hold vacuously through totalised Bochner integrals. -/
theorem ibp_integrable (hp : 1 < p) (φ : SmoothTest Ω) (v : E)
    (U : W1pGraph (ENNReal.ofReal p) μ (Ω : Set E)) :
    Integrable (fun x => W1pGraph.fnL U x * fderiv ℝ (φ : E → ℝ) x v)
      (μ.restrict (Ω : Set E)) ∧
    Integrable (fun x => W1pGraph.gradL U x v * φ x) (μ.restrict (Ω : Set E)) := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (dualExponent (ENNReal.ofReal p)) :=
    holder_dualExponent (Fact.out : 1 ≤ ENNReal.ofReal p)
  letI : Fact (1 ≤ dualExponent (ENNReal.ofReal p)) :=
    ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal p)⟩
  constructor
  · exact scalarTestPair_integrable (P := ENNReal.ofReal p) (Q := dualExponent (ENNReal.ofReal p))
      _ (test_fderiv_memLp φ v (dualExponent (ENNReal.ofReal p))) (W1pGraph.fnL U)
  · apply (scalarTestPair_integrable (P := ENNReal.ofReal p) (Q := dualExponent (ENNReal.ofReal p))
      (φ : E → ℝ) (test_memLp φ (dualExponent (ENNReal.ofReal p)))
      (derivativeApply (p := p) (μ := μ) (Ω := Ω) v (W1pGraph.gradL U))).congr
    filter_upwards [coeFn_derivativeApply (μ := μ) (Ω := Ω) v (W1pGraph.gradL U)] with x hx
    rw [hx]

/-- Classical IBP, reused from the genuine weak-derivative theorem, makes
the functional vanish on every actual smooth compactly supported test graph. -/
theorem ibpFunctional_testGraph (hp : 1 < p) (φ : SmoothTest Ω) (v : E)
    (ψ : testFunctionsNormed (Ω : Set E)) :
    ibpFunctional hp φ v (W1pGraph.testGraphₗ (ENNReal.ofReal p) μ (Ω : Set E) ψ) = 0 := by
  rw [ibpFunctional_apply]
  have hfn : (∫ x, W1pGraph.fnL (W1pGraph.testGraphₗ (ENNReal.ofReal p) μ (Ω : Set E) ψ) x *
      fderiv ℝ (φ : E → ℝ) x v ∂μ.restrict (Ω : Set E)) =
      ∫ x, (ψ : E → ℝ) x * fderiv ℝ (φ : E → ℝ) x v ∂μ := by
    calc
      _ = ∫ x, (ψ : E → ℝ) x * fderiv ℝ (φ : E → ℝ) x v ∂μ.restrict (Ω : Set E) := by
        apply integral_congr_ae
        filter_upwards [W1pGraph.coeFn_fnL_testGraphₗ
          (p := ENNReal.ofReal p) (μ := μ) ψ] with x hx
        rw [hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hzero : (ψ : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (ψ.2.2.2 h))
        rw [hzero, zero_mul])
  have hgr : (∫ x, W1pGraph.gradL (W1pGraph.testGraphₗ (ENNReal.ofReal p) μ (Ω : Set E) ψ) x v *
      φ x ∂μ.restrict (Ω : Set E)) =
      ∫ x, fderiv ℝ (ψ : E → ℝ) x v * φ x ∂μ := by
    calc
      _ = ∫ x, fderiv ℝ (ψ : E → ℝ) x v * φ x ∂μ.restrict (Ω : Set E) := by
        apply integral_congr_ae
        filter_upwards [W1pGraph.coeFn_gradL_testGraphₗ
          (p := ENNReal.ofReal p) (μ := μ) ψ] with x hx
        rw [hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hout : x ∉ tsupport (ψ : E → ℝ) := fun h => hx (ψ.2.2.2 h)
        rw [fderiv_of_notMem_tsupport ℝ hout]
        simp)
  rw [hfn, hgr]
  have hψ1 : ContDiffOn ℝ 1 (ψ : E → ℝ) (Ω : Set E) :=
    (ψ.2.1.of_le (by simp)).contDiffOn
  have hweak := EllipticPdes.hasWeakFDerivOn_fderiv (μ := μ) (Ω := Ω) hψ1
  have hIBP := (hweak v).integral_eq φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have heq : (∫ x, (ψ : E → ℝ) x * fderiv ℝ (φ : E → ℝ) x v ∂μ) =
      -(∫ x, fderiv ℝ (ψ : E → ℝ) x v * φ x ∂μ) := by
    simpa only [smul_eq_mul, mul_comm] using hIBP
  rw [heq, neg_add_cancel]

/-- The actual graph closure inherits the actual IBP identity because its
two integrals form a genuine bounded linear functional. -/
theorem ibpFunctional_W1p0 (hp : 1 < p) (φ : SmoothTest Ω) (v : E)
    (U : W1p0 (ENNReal.ofReal p) μ (Ω : Set E)) :
    ibpFunctional hp φ v (U : W1pGraph (ENNReal.ofReal p) μ (Ω : Set E)) = 0 := by
  have hclosed : IsClosed {V : W1pGraph (ENNReal.ofReal p) μ (Ω : Set E) |
      ibpFunctional hp φ v V = 0} :=
    isClosed_eq (ibpFunctional hp φ v).continuous continuous_const
  have hclosure : (W1p0 (ENNReal.ofReal p) μ (Ω : Set E) :
      Set (W1pGraph (ENNReal.ofReal p) μ (Ω : Set E))) ⊆
      {V | ibpFunctional hp φ v V = 0} :=
    closure_minimal (by rintro _ ⟨ψ, rfl⟩; exact ibpFunctional_testGraph hp φ v ψ) hclosed
  exact hclosure U.property

end WeightedCalderon.GraphDistribution

end
