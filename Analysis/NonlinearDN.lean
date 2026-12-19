module

public import GeometricDN

/-!
# The genuine nonlinear weak DN map on the fractional boundary Banach space

For every actual fractional boundary datum, genuine weak Dirichlet existence
constructs a genuine weak solution. Its proved bounded boundary flux yields a
dual-space element, independent of the actual weak solution and every actual
Sobolev test extension. Uniqueness is proved before choice defines the nonlinear
map. No existence, trace, extension, or DN principle is assumed as a field.

The statements concern the weak DN functional given by the actual coefficient
integral. They assert no unproved pointwise conormal derivative or boundary
regularity theorem. The manuscript's later inverse and noncritical assertions
remain separate proof obligations.
Author: Codex AI, using the attributed proved
Mathlib/EllipticPDE/PDEAtlas analytic foundations in the imported modules.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- The weak DN characterization uses a genuine weak solution with the actual
physical boundary datum, and its actual coefficient pairing against every
genuine Sobolev extension of every geometric test datum. -/
def IsGeometricDN (D : SmoothBoundedDomain (m + 1)) (γ : Space (m + 1) → ℝ)
    (F : BoundaryData D p) (Λ : BoundaryData D p →L[ℝ] ℝ) : Prop :=
  ∃ (u : Space (m + 1) → ℝ) (g : Space (m + 1) → Space (m + 1))
    (hu : IsWeakSolution D.carrier p γ u g),
    geometricTrace D hu.2.1 = boundaryValue D F ∧
    ∀ (Φ : BoundaryData D p) (H : Space (m + 1) → ℝ)
      (h : Space (m + 1) → Space (m + 1)) (hH : MemW1p D.carrier p H h),
      geometricTrace D hH = boundaryValue D Φ → Λ Φ = dnPairing D.carrier p γ g h

/-- Every actual weak solution yields the stated DN characterization. -/
theorem weakDN_isGeometricDN (D : SmoothBoundedDomain (m + 1))
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (htrace : geometricTrace D hu.2.1 = boundaryValue D F) :
    IsGeometricDN D γ F (weakDN D hγ hu) := by
  refine ⟨u, g, hu, htrace, ?_⟩
  intro Φ H h hH hΦ
  exact weakDN_extension_independent D hγ hu Φ hH hΦ

/-- Actual existence and uniqueness of a bounded linear weak DN functional
for each genuine physical fractional boundary datum. -/
theorem exists_unique_geometricDN (D : SmoothBoundedDomain (m + 1))
    (hn : 2 ≤ m + 1) (hp : 1 < p) (γ : Space (m + 1) → ℝ)
    (hγ : SmoothPositiveWeight D.carrier γ) (F : BoundaryData D p) :
    ∃! Λ : BoundaryData D p →L[ℝ] ℝ, IsGeometricDN D γ F Λ := by
  obtain ⟨u, g, hu, htrace, _⟩ := exists_unique_weakDirichlet_geometric D hn hp γ hγ
    (boundaryValue D F) (boundaryValue_regular D F)
  refine ⟨weakDN D hγ hu, weakDN_isGeometricDN D hγ hu F htrace, ?_⟩
  intro Λ hΛ
  obtain ⟨v, h, hv, hvtrace, hΛvalue⟩ := hΛ
  have hDN : weakDN D hγ hv = weakDN D hγ hu :=
    weakDN_eq_of_geometricTrace_eq D hγ hv hu (hvtrace.trans htrace.symm)
  apply ContinuousLinearMap.ext
  intro Φ
  let U := boundaryLifting D hp Φ
  have hU := atlasSobolev_memW1p U
  calc
    Λ Φ = dnPairing D.carrier p γ h (atlasGradient U) :=
      hΛvalue Φ (atlasValue U) (atlasGradient U) hU (geometricTrace_boundaryLifting D hp Φ)
    _ = weakDN D hγ hv Φ :=
      (weakDN_extension_independent D hγ hv Φ hU (geometricTrace_boundaryLifting D hp Φ)).symm
    _ = weakDN D hγ hu Φ := congrArg (fun L : BoundaryData D p →L[ℝ] ℝ ↦ L Φ) hDN

/-- The actual nonlinear weak DN map on the genuine fractional boundary Banach
space. Choice is applied only after actual existence and uniqueness were proved. -/
def nonlinearDN (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ) :
    BoundaryData D p → (BoundaryData D p →L[ℝ] ℝ) :=
  fun F ↦ (exists_unique_geometricDN D hn hp γ hγ F).choose

theorem nonlinearDN_spec (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (F : BoundaryData D p) :
    IsGeometricDN D γ F (nonlinearDN D hn hp γ hγ F) :=
  (exists_unique_geometricDN D hn hp γ hγ F).choose_spec.1

/-- The nonlinear map equals the actual boundary flux of every actual weak
solution with its physical boundary datum. -/
theorem nonlinearDN_eq_weakDN (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (htrace : geometricTrace D hu.2.1 = boundaryValue D F) :
    nonlinearDN D hn hp γ hγ F = weakDN D hγ hu :=
  ((exists_unique_geometricDN D hn hp γ hγ F).choose_spec.2
    (weakDN D hγ hu) (weakDN_isGeometricDN D hγ hu F htrace)).symm

/-- The actual map has the exact source coefficient-integral formula for every
actual weak solution and every genuine Sobolev test extension of the geometric trace. -/
theorem nonlinearDN_apply (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) {γ u H : Space (m + 1) → ℝ}
    {g h : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (htrace : geometricTrace D hu.2.1 = boundaryValue D F)
    (Φ : BoundaryData D p) (hH : MemW1p D.carrier p H h)
    (hΦ : geometricTrace D hH = boundaryValue D Φ) :
    nonlinearDN D hn hp γ hγ F Φ = dnPairing D.carrier p γ g h := by
  rw [nonlinearDN_eq_weakDN D hn hp hγ hu F htrace]
  exact weakDN_extension_independent D hγ hu Φ hH hΦ

/-- The actual finite p-energy is exactly 1/p times the nonlinear DN
self-evaluation on its physical fractional boundary datum. -/
theorem energy_from_nonlinearDN (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F : BoundaryData D p) (htrace : geometricTrace D hu.2.1 = boundaryValue D F) :
    Integrable (fun x ↦ γ x * ‖g x‖ ^ p) (domainMeasure D.carrier) ∧
      energy D.carrier p γ g = (1 / p) * nonlinearDN D hn hp γ hγ F F := by
  rw [nonlinearDN_eq_weakDN D hn hp hγ hu F htrace]
  exact energy_from_weakDN D hγ hu F htrace

end WeightedCalderon.WeakProblem
