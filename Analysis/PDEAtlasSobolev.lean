module

public import WeakProblemBridge
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Convergence
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.FiniteExponent
public import PDE.FDeriv.Operators

/-!
# Identifying actual weak-gradient representatives with the geometric-trace model

The functions and gradients in `WeakProblem.MemW1p` are packaged into the
PDEAtlas Sobolev graph, with actual a.e. identities for the function and the
Euclidean-valued gradient. Each coordinate distributional identity follows
from the original arbitrary-direction integration-by-parts identity. The
construction does not postulate an identification of Sobolev models.

Reused definitions and proved constructors: PDEAtlas Team, Apache-2.0,
commit `5667695a5658fd715b2b0066e961f33fe056b258`, selectively backported and
kernel-rechecked with the project's pinned Lean 4.35.0. Mathlib supplies the
actual finite-dimensional coordinate projections and Lp operations.
Author of this bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]

/-- Restricting the actual Euclidean gradient to one coordinate preserves Lp. -/
theorem MemW1p.coordinate_memLp {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (i : Fin n) :
    MemLp (fun x ↦ g x i) (ENNReal.ofReal p) (domainMeasure Ω) := by
  simpa only [Function.comp_def, EuclideanSpace.proj, PiLp.proj_apply] using
    (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).comp_memLp' hu.gradient_memLp

/-- The arbitrary-direction weak-gradient identity gives the actual coordinate
distributional derivative used by the geometric trace library. -/
theorem MemW1p.coordinate_weakDerivative {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (i : Fin n) :
    SobolevSpace.HasWeakDerivativeOn (Ω : Set (Space n)) [i] u (fun x ↦ g x i) := by
  refine ⟨SobolevSpace.memLp_locallyIntegrableOn_domain hu.value_memLp Fact.out,
    SobolevSpace.memLp_locallyIntegrableOn_domain (hu.coordinate_memLp i) Fact.out, ?_⟩
  intro φ hφ
  let ψ : SmoothTest Ω := ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have h := (hu.weakGradient ψ (EuclideanSpace.single i 1)).2.2
  simpa [PDE.iteratedPartialDeriv, PDE.partialDeriv, ψ,
    EuclideanSpace.inner_single_right, domainMeasure, SobolevSpace.domainMeasure] using h

/-- Explicit first-order rows: the original function and its actual gradient
coordinates. -/
def atlasRows (u : Space n → ℝ) (g : Space n → Space n) :
    DerivIndex n 1 → Space n → ℝ :=
  firstOrderRows u (fun i x ↦ g x i)

theorem MemW1p.atlasRows_memLp {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (a : DerivIndex n 1) :
    MemLp (atlasRows u g a) (ENNReal.ofReal p) (domainMeasure Ω) := by
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · simpa only [atlasRows, firstOrderRows_baseIndex] using hu.value_memLp
  · simpa only [atlasRows, firstOrderRows_singleDerivIndex] using hu.coordinate_memLp i

theorem MemW1p.atlasRows_weakDerivative {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (a : DerivIndex n 1) :
    SobolevSpace.HasWeakDerivativeOn (Ω : Set (Space n)) a.toList u (atlasRows u g a) := by
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · simpa only [atlasRows, firstOrderRows_baseIndex, baseIndex_toList] using
      SobolevSpace.hasWeakDerivativeOn_nil
        (SobolevSpace.memLp_locallyIntegrableOn_domain hu.value_memLp Fact.out)
  · simpa only [atlasRows, firstOrderRows_singleDerivIndex, singleDerivIndex_toList] using
      hu.coordinate_weakDerivative i

/-- Package an actual weak representative into the actual Sobolev graph used
by the geometric trace. All weak-derivative fields are proved above. -/
def MemW1p.toAtlasSobolev {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) :
    SobolevSpace.GraphSpace.WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)) :=
  mkWkpSpaceOnOfWeakDerivatives u (atlasRows u g)
    (firstOrderRows_baseIndex _ _) hu.atlasRows_memLp hu.atlasRows_weakDerivative

/-- Every coordinate of the constructed Sobolev graph is its actual weak row. -/
theorem MemW1p.toAtlasSobolev_coordinate_ae {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) (a : DerivIndex n 1) :
    ((hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) a :
      Space n → ℝ) =ᵐ[domainMeasure Ω] atlasRows u g a :=
  mkWkpSpaceOnOfWeakDerivatives_apply_ae u (atlasRows u g)
    (firstOrderRows_baseIndex _ _) hu.atlasRows_memLp hu.atlasRows_weakDerivative a

/-- The geometric-trace Sobolev element represents the original function a.e. -/
theorem MemW1p.toAtlasSobolev_value_ae {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) :
    (wkpCoordinateCLM (baseIndex n 1) hu.toAtlasSobolev : Space n → ℝ)
      =ᵐ[domainMeasure Ω] u := by
  simpa only [wkpCoordinateCLM_apply, atlasRows, firstOrderRows_baseIndex] using
    hu.toAtlasSobolev_coordinate_ae (baseIndex n 1)

/-- The geometric-trace Sobolev element has the original actual gradient a.e. -/
theorem MemW1p.toAtlasSobolev_gradient_ae {u : Space n → ℝ} {g : Space n → Space n}
    (hu : MemW1p Ω p u g) :
    (wkpGradientCLM hu.toAtlasSobolev : Space n → Space n) =ᵐ[domainMeasure Ω] g := by
  have hrows : ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin n,
      ((hu.toAtlasSobolev : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)))
        (singleDerivIndex n i)) x = g x i := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hu.toAtlasSobolev_coordinate_ae (singleDerivIndex n i)] with x hx
    simpa only [atlasRows, firstOrderRows_singleDerivIndex] using hx
  filter_upwards [wkpGradientCLM_apply_ae hu.toAtlasSobolev, hrows] with x hx hrow
  ext i
  exact (hx i).trans (hrow i)

end WeightedCalderon.WeakProblem
