module

public import PDEAtlasSobolev
public import GraphDistribution

/-!
# Actual weak representatives of every geometric-trace Sobolev element

The converse model bridge is proved using coordinate distributional identities
and the proved finite-basis weak Frechet derivative theorem from EllipticPDE
(`HasWeakFDerivOn.of_basis`, Alejandro Soto Franco, Apache-2.0, immutable pin
`216a5e796a8296878a5fe70b9bb4cfa4d0ea6538`). All arbitrary-direction products
are proved integrable by the actual Lp Holder pairing. Together with
PDEAtlasSobolev, this prevents loss of the allowed fractional boundary data
when reusing PDEAtlas's trace lifting.

PDEAtlas graph/coordinate proofs are reused under Apache-2.0 at commit
`5667695a5658fd715b2b0066e961f33fe056b258` and rechecked with Lean 4.35.0.
Author of the new bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Sobolev Distributions
open SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual value representative of a geometric-trace Sobolev graph. -/
def atlasValue (U : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) : Space n → ℝ :=
  wkpCoordinateCLM (baseIndex n 1) U

/-- Actual Euclidean gradient representative of the same graph. -/
def atlasGradient (U : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
    Space n → Space n := wkpGradientCLM U

/-- The coordinate weak-derivative relations supply a genuine weak Frechet
derivative in every direction, by the already proved finite-basis theorem. -/
theorem atlasSobolev_hasWeakFDeriv
    (U : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
    HasWeakFDerivOn Ω (atlasValue U)
      (fun x ↦ InnerProductSpace.toDual ℝ (Space n) (atlasGradient U x)) (domainMeasure Ω) := by
  letI : IsLocallyFiniteMeasure (domainMeasure Ω) := by
    unfold domainMeasure
    infer_instance
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G : Space n → Space n →L[ℝ] ℝ :=
    fun x ↦ InnerProductSpace.toDual ℝ (Space n) (atlasGradient U x)
  have huLocal : LocallyIntegrableOn (atlasValue U) (Ω : Set (Space n)) (domainMeasure Ω) :=
    ((Lp.memLp (wkpCoordinateCLM (baseIndex n 1) U)).locallyIntegrable Fact.out).locallyIntegrableOn
      (Ω : Set (Space n))
  apply HasWeakFDerivOn.of_basis b huLocal
  intro i
  have hcoord :
      (((U : WkpAmbientOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n)))
        (singleDerivIndex n i)) : Space n → ℝ) =ᵐ[domainMeasure Ω] fun x ↦ G x (b i) := by
    filter_upwards [wkpGradientCLM_apply_ae U] with x hx
    simpa only [G, b, atlasGradient, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using (hx i).symm
  have hgLp : MemLp (fun x ↦ G x (b i)) (ENNReal.ofReal p) (domainMeasure Ω) :=
    (Lp.memLp _).ae_eq hcoord
  apply hasWeakLineDerivOn_iff.mpr
  refine ⟨huLocal, (hgLp.locallyIntegrable Fact.out).locallyIntegrableOn _, ?_⟩
  intro φ hφ hc hs
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (Space n)) ℝ (⊤ : ℕ∞) :=
    ⟨φ, hφ, hc, subset_univ _⟩
  have hw : SobolevSpace.HasWeakDerivativeOn (Ω : Set (Space n)) [i]
      (atlasValue U) (fun x ↦ G x (b i)) := by
    have h := (U.property (singleDerivIndex n i)).congr_ae (ae_eq_refl _) hcoord
    simpa only [singleDerivIndex_toList, atlasValue, wkpCoordinateCLM_apply] using h
  have hid := hw.integral_identity ψ hs
  simpa only [PDE.iteratedPartialDeriv, PDE.partialDeriv, ψ, List.length_cons,
    List.length_nil, zero_add, pow_one, neg_one_mul, smul_eq_mul, b,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    domainMeasure, SobolevSpace.domainMeasure, mul_comm] using hid

/-- Every geometric-trace Sobolev element has an actual finite-energy weak
representative in the original function/gradient model. Both IBP integrands
are genuinely integrable. -/
theorem atlasSobolev_memW1p
    (U : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
    MemW1p Ω p (atlasValue U) (atlasGradient U) := by
  have huLp : MemLp (atlasValue U) (ENNReal.ofReal p) (domainMeasure Ω) := Lp.memLp _
  have hgLp : MemLp (atlasGradient U) (ENNReal.ofReal p) (domainMeasure Ω) := Lp.memLp _
  refine ⟨huLp, hgLp, ?_⟩
  intro φ v
  let Q := GraphDistribution.dualExponent (ENNReal.ofReal p)
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) Q :=
    GraphDistribution.holder_dualExponent Fact.out
  letI : Fact (1 ≤ Q) := ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal p)⟩
  have hleft : Integrable
      (fun x ↦ atlasValue U x * fderiv ℝ (φ : Space n → ℝ) x v) (domainMeasure Ω) := by
    have h : MemLp (fun x ↦ atlasValue U x * fderiv ℝ (φ : Space n → ℝ) x v)
        1 (domainMeasure Ω) := huLp.mul (GraphDistribution.test_fderiv_memLp φ v Q)
    exact memLp_one_iff_integrable.mp h
  have hgv : MemLp (fun x ↦ ⟪atlasGradient U x, v⟫_ℝ)
      (ENNReal.ofReal p) (domainMeasure Ω) := by
    refine MemLp.ae_eq ?_
      ((InnerProductSpace.toDual ℝ (Space n) v).comp_memLp' hgLp)
    exact Eventually.of_forall (fun x ↦ by
      simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply]
      exact (real_inner_comm v (atlasGradient U x)).symm)
  have hright : Integrable
      (fun x ↦ ⟪atlasGradient U x, v⟫_ℝ * φ x) (domainMeasure Ω) := by
    have h : MemLp (fun x ↦ ⟪atlasGradient U x, v⟫_ℝ * φ x) 1 (domainMeasure Ω) :=
      hgv.mul (GraphDistribution.test_memLp φ Q)
    exact memLp_one_iff_integrable.mp h
  refine ⟨hleft, hright, ?_⟩
  have h := (atlasSobolev_hasWeakFDeriv U v).integral_eq
    φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  simpa only [InnerProductSpace.toDual_apply_apply, smul_eq_mul, mul_comm] using h

/-- Reading actual representatives and packaging them back recovers the
original Sobolev graph. This is an actual proved model identification. -/
theorem atlasSobolev_roundTrip
    (U : WkpSpaceOn n 1 (ENNReal.ofReal p) (Ω : Set (Space n))) :
    (atlasSobolev_memW1p U).toAtlasSobolev = U := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i, rfl⟩
  · filter_upwards [(atlasSobolev_memW1p U).toAtlasSobolev_value_ae] with x hx
    exact hx
  · filter_upwards [(atlasSobolev_memW1p U).toAtlasSobolev_coordinate_ae (singleDerivIndex n i),
      wkpGradientCLM_apply_ae U] with x hx hgrad
    have hxi := hx
    simp only [atlasRows, firstOrderRows_singleDerivIndex, atlasGradient] at hxi
    exact hxi.trans (hgrad i)

end WeightedCalderon.WeakProblem
