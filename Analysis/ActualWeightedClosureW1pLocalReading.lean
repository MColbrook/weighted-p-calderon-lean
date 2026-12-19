module
public import ActualDenseLpReadoutIdentification
public import SuperquadraticGradientRepresentation
/-! Genuine all-W01p interpretation of the actual weighted-completion H1
reader. Scalar and gradient identifications follow from the true dense
smooth graph family, simultaneously in Lp and H1; the exterior zero reading
is the existing genuine closed constraint. No reconstruction certificate.
Codex AI, reusing the attributed graph/density/readout proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1≤ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2<p) (hC : 0≤C)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x∂domainMeasure D.carrier,0≤γ x)
    (hγC : ∀ᵐ x∂domainMeasure D.carrier,γ x≤C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "E" => Space (m+1)
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ:=(volume : Measure E)) (Ω:=(D.carrier : Set E)) C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => graphEmbeddingL D C hp hC γ a hγm hγnonneg hγC ha
local notation "te" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

theorem actual_weighted_H1_reader_on_all_original_W1p0
    (V : Set E) (hV : IsOpen V) (I : (M).toSubmodule→L[ℝ] H¹(V))
    (hI : ∀ φ:SmoothTest D.carrier,I (te φ)=testRestriction D V hV φ)
    (U : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set E)) :
    (wkpBaseCoordinateCLM (I (e U)) : E→ℝ)
      =ᵐ[volume.restrict ((D.carrier : Set E)∩V)] (W1p0.fnL U : E→ℝ) ∧
    (wkpGradientCLM (I (e U)) : E→E)
      =ᵐ[volume.restrict ((D.carrier : Set E)∩V)] (DirichletGraph.vectorGradient U : E→E) ∧
    (∀ᵐ x∂SobolevSpace.domainMeasure (m+1) V,x∉D.carrier → wkpBaseCoordinateCLM (I (e U)) x=0) := by
  let ν := volume.restrict ((D.carrier : Set E)∩V)
  have hνΩ : ν≤domainMeasure D.carrier := Measure.restrict_mono inter_subset_left le_rfl
  have hνV : ν≤SobolevSpace.domainMeasure (m+1) V := Measure.restrict_mono inter_subset_right le_rfl
  let S := sourceTestLinear (p:=p) D
  let R₁ : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set E) →L[ℝ] Lp ℝ (ENNReal.ofReal p) (domainMeasure D.carrier) := W1p0.fnL
  let R₂ := (wkpBaseCoordinateCLM.comp I).comp e
  have hTests₀ (φ:SmoothTest D.carrier) : (R₁ (S φ) : E→ℝ)=ᵐ[ν](R₂ (S φ) : E→ℝ) := by
    have h₁ := (SingularSource.sourceTestGraph_value (p:=p) D φ).filter_mono (ae_mono hνΩ)
    have h₂ : (wkpBaseCoordinateCLM (I (te φ)) : E→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) V] (φ : E→ℝ) := by
      rw [hI φ]
      exact testRestrictionFun_base D V φ
    filter_upwards [h₁,h₂.filter_mono (ae_mono hνV)] with x hx hy
    exact hx.trans hy.symm
  have hValue := PointwiseClosed.actual_Lp_readouts_eq_of_dense_tests
    (domainMeasure D.carrier) (SobolevSpace.domainMeasure (m+1) V) ν hνΩ hνV
    S (sourceTestLinear_denseRange D) R₁ R₂ hTests₀ U
  let G₁ : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set E) →L[ℝ] Lp E (ENNReal.ofReal p) (domainMeasure D.carrier) := DirichletGraph.vectorGradient
  let G₂ := (wkpGradientCLM.comp I).comp e
  have hTests₁ (φ:SmoothTest D.carrier) : (G₁ (S φ) : E→E)=ᵐ[ν](G₂ (S φ) : E→E) := by
    have h₁ := (SingularSource.sourceTestGraph_gradient (p:=p) D φ).filter_mono (ae_mono hνΩ)
    have h₂ : (wkpGradientCLM (I (te φ)) : E→E)
        =ᵐ[SobolevSpace.domainMeasure (m+1) V] gradient (φ : E→ℝ) := by
      rw [hI φ]
      exact testRestrictionFun_gradient D V φ
    filter_upwards [h₁,h₂.filter_mono (ae_mono hνV)] with x hx hy
    exact hx.trans hy.symm
  have hGradient := PointwiseClosed.actual_Lp_readouts_eq_of_dense_tests
    (domainMeasure D.carrier) (SobolevSpace.domainMeasure (m+1) V) ν hνΩ hνV
    S (sourceTestLinear_denseRange D) G₁ G₂ hTests₁ U
  exact ⟨hValue.symm,hGradient.symm,representative_zero_outside D C hp hC γ a hγm hγnonneg hγC ha V hV I hI (e U)⟩

end WeightedCalderon.SuperquadraticSource
end
