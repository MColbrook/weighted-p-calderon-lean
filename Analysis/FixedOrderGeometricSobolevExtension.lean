module
public import FixedOrderWeightedSobolevReflection
public import PDE.Spaces.Sobolev.Extension.VectorValued.Geometric.Assembly
/-! All positive graph orders share ONE fixed reflection moment order. Flattening,
localization and the physical Lp extension are reused unchanged from PDEAtlas
Team's Apache-2.0 Geometric extension assembly. Codex AI. -/
@[expose] public noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped ENNReal Sobolev
namespace WeightedCalderon.CommonSobolevExtension
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.VectorValued
open SobolevSpace.VectorValued.GeometricExtension
set_option autoImplicit false
variable {n M j : ℕ} [Fact (0 < n)] {Ω : Opens ℝ^n}
  [hΩ : Boundary.C1ExtensionAtlas n (Ω : Set ℝ^n)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def fixedBoundarySobolev (hj : j ≤ M) (hjp : 0 < j)
    (hE : ∀ i,ContDiff ℝ j (hΩ.chart i))
    (hEi : ∀ i,ContDiff ℝ j (hΩ.chart i).symm) (i : Fin hΩ.N) :
    W^{j,p}(Ω;F) →L[ℝ] W^{j,p}(ℝ^n;F) :=
  (localizeSobolev hjp hE i).comp
    ((fixedWeightedReflection n M j p hj).comp (flattenSobolev hjp hEi i))

theorem fixedBoundarySobolev_base (hj : j ≤ M) (hjp : 0 < j)
    (hE : ∀ i,ContDiff ℝ j (hΩ.chart i))
    (hEi : ∀ i,ContDiff ℝ j (hΩ.chart i).symm) (i : Fin hΩ.N)
    (U : W^{j,p}(Ω;F)) :
    coordinateCLM (baseIndex n j) (fixedBoundarySobolev hj hjp hE hEi i U) =
      boundaryExtensionLp M i (coordinateCLM (baseIndex n j) U) := by
  dsimp only [fixedBoundarySobolev,boundaryExtensionLp,ContinuousLinearMap.comp_apply]
  rw [localizeSobolev_base,fixedWeightedReflection_base,flattenSobolev_base]

def fixedPositiveGeometricExtension (hj : j ≤ M) (hjp : 0 < j)
    (hE : ∀ i,ContDiff ℝ j (hΩ.chart i))
    (hEi : ∀ i,ContDiff ℝ j (hΩ.chart i).symm) :
    W^{j,p}(Ω;F) →L[ℝ] W^{j,p}(ℝ^n;F) :=
  (interMultiplier (Ω := ⊤) (V := Ω) hΩ.interiorCutoff
    hΩ.interiorCutoff_support).comp
      (SobolevSpace.VectorValued.restrictCLM (inf_le_left : Ω ⊓ ⊤ ≤ Ω)) +
    ∑ i : Fin hΩ.N,fixedBoundarySobolev hj hjp hE hEi i

theorem fixedPositiveGeometricExtension_base (hj : j ≤ M) (hjp : 0 < j)
    (hE : ∀ i,ContDiff ℝ j (hΩ.chart i))
    (hEi : ∀ i,ContDiff ℝ j (hΩ.chart i).symm)
    (U : W^{j,p}(Ω;F)) :
    coordinateCLM (baseIndex n j) (fixedPositiveGeometricExtension hj hjp hE hEi U) =
      extensionLp M (coordinateCLM (baseIndex n j) U) := by
  simp only [fixedPositiveGeometricExtension,extensionLp,add_apply,sum_apply,
    ContinuousLinearMap.comp_apply,map_add,map_sum,interMultiplier_base_eq,
    fixedBoundarySobolev_base]
  rfl

theorem restrict_fixedPositiveGeometricExtension (hj : j ≤ M) (hjp : 0 < j)
    (hE : ∀ i,ContDiff ℝ j (hΩ.chart i))
    (hEi : ∀ i,ContDiff ℝ j (hΩ.chart i).symm)
    (U : W^{j,p}(Ω;F)) :
    SobolevSpace.VectorValued.restrictCLM (le_top : Ω ≤ ⊤)
      (fixedPositiveGeometricExtension hj hjp hE hEi U) = U := by
  apply baseCoordinateCLM_injective
  change Lp.restrictionCLMOfLE _ (coordinateCLM (baseIndex n j)
    (fixedPositiveGeometricExtension hj hjp hE hEi U)) = coordinateCLM (baseIndex n j) U
  rw [fixedPositiveGeometricExtension_base,restrict_extensionLp]
end WeightedCalderon.CommonSobolevExtension
