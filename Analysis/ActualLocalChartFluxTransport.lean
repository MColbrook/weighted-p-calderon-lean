/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team; local-test adaptation Codex AI.
-/
module
public import PDE.Elliptic.Regularity.Boundary.Flux.CutoffIdentity
import Mathlib.Tactic

/-! Actual chart flux transport uses only true native H10 tests supported in
the chart source. The real pulled-back test has indicator support, proved
from its constructed base row. Global flux equations are not inferred.
Attributed local-test adaptation of PDEAtlas Apache-2.0 Flux SourceIdentity,
TargetIdentity and CutoffIdentity at immutable
5667695a5658fd715b2b0066e961f33fe056b258, exact Lean4.35.0. -/
@[expose] public noncomputable section
open scoped Sobolev
open TopologicalSpace
open scoped Distributions
namespace PDE.Elliptic.Regularity.Boundary
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal RealInnerProductSpace
variable {n : ℕ} [Fact (0 < n)] {Ω : Set (ℝ^n)}
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_local_weakFlux_chartPullback_source_identity
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hweak : ∀ v : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i, ⟪q i, derivCoordCLM i v⟫) = ⟪f, baseCoordCLM v⟫)
    (φ : TestFunctionOn n
      (SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a).target) :
    let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
    (∫ x in E.source, ∑ i : Fin n, q i x *
      (∑ j : Fin n, (∂[j] φ.1.toFun) (E x) *
        ((∂[i] (fun z ↦ E z)) x) j)) =
      ∫ x in E.source, f x * φ.1.toFun (E x) := by
  classical
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  obtain ⟨Φ, hbase, hderiv⟩ := TestFunctionPullback.exists_chartTest_pullback hΩ a φ
  have hPhiSupport : ∀ᵐ x ∂domainMeasure n Ω,
      x ∉ (hΩ.chart a).source → baseCoordCLM Φ x=0 := by
    filter_upwards [hbase] with x hx hnot
    rw [show baseCoordCLM Φ x=TestFunctionPullback.pullbackBase hΩ a φ x from hx]
    unfold TestFunctionPullback.pullbackBase
    change E.source.indicator _ x=0
    exact indicator_of_notMem (fun h => hnot h.1) _
  have hterm (i : Fin n) : Integrable
      (fun x ↦ q i x * derivCoordCLM i Φ x) (domainMeasure n Ω) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) (q i) (derivCoordCLM i Φ)
  have hglobal :
      (∫ x, ∑ i : Fin n, q i x * derivCoordCLM i Φ x ∂domainMeasure n Ω) =
        ∫ x, f x * baseCoordCLM Φ x ∂domainMeasure n Ω := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hweak Φ hPhiSupport
  have hSΩ : E.source ⊆ Ω := fun _ hx ↦ hx.2
  have hind (g : ℝ^n → ℝ) :
      (∫ x, E.source.indicator g x ∂domainMeasure n Ω) = ∫ x in E.source, g x := by
    rw [integral_indicator E.open_source.measurableSet]
    rw [show (domainMeasure n Ω).restrict E.source = volume.restrict E.source by
      exact Measure.restrict_restrict_of_subset hSΩ]
  have hleft : (fun x ↦ ∑ i : Fin n, q i x * derivCoordCLM i Φ x)
      =ᵐ[domainMeasure n Ω] E.source.indicator (fun x ↦ ∑ i : Fin n, q i x *
        (∑ j : Fin n, (∂[j] φ.1.toFun) (E x) *
          (fderiv ℝ (fun z ↦ E z) x (EuclideanSpace.single i 1)) j)) := by
    filter_upwards [ae_all_iff.mpr hderiv] with x hx
    by_cases hxS : x ∈ E.source
    · rw [indicator_of_mem hxS]
      apply Finset.sum_congr rfl
      intro i _
      rw [show derivCoordCLM i Φ x =
        TestFunctionPullback.pullbackDerivative hΩ a φ i x from hx i]
      unfold TestFunctionPullback.pullbackDerivative
      change q i x * E.source.indicator _ x = _
      rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS]
      apply Finset.sum_eq_zero
      intro i _
      rw [show derivCoordCLM i Φ x =
        TestFunctionPullback.pullbackDerivative hΩ a φ i x from hx i]
      unfold TestFunctionPullback.pullbackDerivative
      change q i x * E.source.indicator _ x = _
      rw [indicator_of_notMem hxS, mul_zero]
  have hright : (fun x ↦ f x * baseCoordCLM Φ x) =ᵐ[domainMeasure n Ω]
      E.source.indicator (fun x ↦ f x * φ.1.toFun (E x)) := by
    filter_upwards [hbase] with x hx
    rw [show baseCoordCLM Φ x = TestFunctionPullback.pullbackBase hΩ a φ x from hx]
    change f x * E.source.indicator (fun z ↦ φ.1.toFun (E z)) x = _
    by_cases hxS : x ∈ E.source <;> simp [hxS]
  rw [integral_congr_ae hleft, integral_congr_ae hright, hind, hind] at hglobal
  exact hglobal


theorem actual_local_weakFlux_chartPullback_target_identity
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hweak : ∀ v : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i, ⟪q i, derivCoordCLM i v⟫) = ⟪f, baseCoordCLM v⟫)
    (φ : TestFunctionOn n
      (SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a).target) :
    let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
    (∫ y in E.target,
      ⟪piolaTransform E (fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) y,
        WithLp.toLp 2 (fun j ↦ (∂[j] φ.1.toFun) y)⟫) =
      ∫ y in E.target,
        (|(fderiv ℝ (fun z ↦ E.symm z) y).det| * f (E.symm y)) * φ.1.toFun y := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hSymm : ContDiff ℝ 1 (fun y ↦ E.symm y) := by
    simpa [E, SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ] using
      hΩ.chart_symm_contDiff a
  dsimp only
  rw [← integral_source_flux_pairing_eq E hSymm,
    ← integral_source_load_pairing_eq E hSymm]
  simp only [inner_adjoint_eq_sum_coordinates]
  exact actual_local_weakFlux_chartPullback_source_identity hΩ a q f hweak φ


theorem actual_local_weakFlux_chartPullback_cutoff_identity
    (hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin hΩ.N)
    (q : Fin n → DerivLp n 2 Ω) (f : DerivLp n 2 Ω)
    (hweak : ∀ v : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ (hΩ.chart a).source → baseCoordCLM v x=0) →
      (∑ i, ⟪q i, derivCoordCLM i v⟫) = ⟪f, baseCoordCLM v⟫)
    (χ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) (hχ : tsupport χ.toFun ⊆ (hΩ.chart a).target)
    (Q : Fin n → DerivLp n 2 (HalfSpace.upper n))
    (F : DerivLp n 2 (HalfSpace.upper n))
    (hQ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ tsupport χ.toFun →
      ∀ i : Fin n, Q i y =
        (piolaTransform (hΩ.chart a) (fun x ↦ WithLp.toLp 2 (fun j ↦ q j x)) y) i)
    (hF : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ tsupport χ.toFun →
      F y = |(fderiv ℝ (fun z ↦ (hΩ.chart a).symm z) y).det| *
        f ((hΩ.chart a).symm y))
    (v : H¹₀(HalfSpace.upper n)) :
    (∑ i, ⟪Q i, derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫) =
      ⟪F, baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫ := by
  apply weakDivergence_cutoff_pairing_of_testFunctions
  intro φ
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  let ψ : TestFunctionOn n (HalfSpace.upper n) :=
    ⟨TestFunction.mul χ φ.1, tsupport_mul_subset_right.trans φ.2⟩
  have hψχ : tsupport ψ.1.toFun ⊆ tsupport χ.toFun := tsupport_mul_subset_left
  have hψE : tsupport ψ.1.toFun ⊆ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact fun y hy ↦ ⟨hχ (hψχ hy), ψ.2 hy⟩
  let ψE : TestFunctionOn n E.target := ⟨ψ.1, hψE⟩
  have hEupper : E.target ⊆ HalfSpace.upper n :=
    SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_subset_upper a
  rw [cutoffH10_testFunction]
  change (∑ i, ⟪Q i, derivCoordCLM i (testFunctionToH10 ψ)⟫) =
    ⟪F, baseCoordCLM (testFunctionToH10 ψ)⟫
  apply weakDivergence_test_pairing_of_restricted_integral
    (HalfSpace.isOpen_upper n).measurableSet hEupper Q F ψ hψE
    (fun y i ↦ (piolaTransform E (fun x ↦ WithLp.toLp 2 (fun j ↦ q j x)) y) i)
    (fun y ↦ |(fderiv ℝ (fun z ↦ E.symm z) y).det| * f (E.symm y))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hEupper hQ] with y hy hyψ
    exact hy (hψχ hyψ)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hEupper hF] with y hy hyψ
    exact hy (hψχ hyψ)
  · have h := actual_local_weakFlux_chartPullback_target_identity hΩ a q f hweak ψE
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h


end PDE.Elliptic.Regularity.Boundary
