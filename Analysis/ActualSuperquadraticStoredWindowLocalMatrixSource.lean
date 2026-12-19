module
public import ActualSuperquadraticStoredWindowWeakSource
public import FullPaperPhysicalSplitLocalMatrixEquation
public import NativeCompactTestSource
public import ActualSuperquadraticGreenWindowAccessors
/-! Literal local joined-room matrix PDE for EVERY rough load supported in the
SAME stored SUPER window. Matching rows are genuine coefficient identities,
not a PDE or source certificate; the actual source state and gluing are fixed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.DistributionRegularity
open WeightedCalderon.ExteriorHilbert WeightedCalderon.ConductivityMetric
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem SuperquadraticCompactGreenWindow.local_matrix_source
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X))
    (T : Set X) (g : CalderonN.MetricField (m+1)) (K : Set X)
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K)
    (hΓD : frontier (D.carrier : Set X)⊆frontier (O : Set X))
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hMatch : ∀ x∈(D.carrier : Set X)∩w.room,∀ i j,
      CalderonN.divergenceCoeff g x i j=WeightedCalderon.LinearizedLocal.coefficient p γ a i j x)
    (hE : ∀ i j,(bE i j : X→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set X)]
      fun x => CalderonN.divergenceCoeff g x i j)
    (F : DerivLp (m+1) 2 (Dhat.carrier : Set X))
    (hF : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X),
      x∉w.room → F x=0) :
    let S := frontier (Dhat.carrier : Set X)
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
    let P := w.gluing (exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L w.gluing F)
    ∀ φ : PalomarPaper.SmoothTest w.room,
      Integrable (PalomarPaper.matrixPairDensity (CalderonN.divergenceCoeff g)
        (wkpGradientCLM P) (gradient φ.toFun))
        (SobolevSpace.domainMeasure (m+1) (w.room : Set X)) ∧
      Integrable (fun x => F x*φ x) (SobolevSpace.domainMeasure (m+1) (w.room : Set X)) ∧
      (∫ x,PalomarPaper.matrixPairDensity (CalderonN.divergenceCoeff g)
        (wkpGradientCLM P) (gradient φ.toFun) x
        ∂SobolevSpace.domainMeasure (m+1) (w.room : Set X))=
        ∫ x,F x*φ x ∂SobolevSpace.domainMeasure (m+1) (w.room : Set X) := by
  dsimp only
  let S := frontier (Dhat.carrier : Set X)
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
  let P := w.gluing (exteriorFullWindowSource O Dhat.carrier S bE hB M.toSubmodule L w.gluing F)
  let U := restrictCLM Dhat.carrier.isOpen.measurableSet (subset_univ (Dhat.carrier : Set X)) P
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat (CalderonN.divergenceCoeff w.model)
    (smoothMetric_divergenceCoeff_global w.model w.smoothModel) 1)
  have hRep (i j : Fin (m+1)) : (A i j : X→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)]
        fun x => CalderonN.divergenceCoeff w.model x i j :=
    globalSmoothTensorGraph_base_ae Dhat (CalderonN.divergenceCoeff w.model)
      (smoothMetric_divergenceCoeff_global w.model w.smoothModel) 1 i j
  have hModel (x : X) (hx : x∈w.room) :
      CalderonN.divergenceCoeff w.model x=CalderonN.divergenceCoeff g x :=
    congrArg (fun N : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => Real.sqrt N.det • N⁻¹)
      (w.modelMatches (w.nativeWindow.room_inside hx))
  have hd : (D.carrier : Set X)⊆Dhat.carrier := subset_closure.trans hClosure
  have ho : (O : Set X)⊆Dhat.carrier := by rw [hExterior]; exact sdiff_subset
  have hAD (i j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure D.carrier,x∈w.room →
        A i j x=WeightedCalderon.LinearizedLocal.coefficient p γ a i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hd (hRep i j),
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD hxW
    exact hx.trans ((congrFun (congrFun (hModel x hxW) i) j).trans (hMatch x ⟨hxD,hxW⟩ i j))
  have hAO (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),x∈w.room → A i j x=bE i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ho (hRep i j),hE i j] with x hx he hxW
    exact hx.trans ((congrFun (congrFun (hModel x hxW) i) j).trans he.symm)
  have hAC (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X),
        x∈w.room → A i j x=CalderonN.divergenceCoeff g x i j := by
    filter_upwards [hRep i j] with x hx hxW
    exact hx.trans (congrFun (congrFun (hModel x hxW) i) j)
  have hGrad := wkpGradientCLM_restrictCLM_ae Dhat.carrier.isOpen.measurableSet
    (subset_univ (Dhat.carrier : Set X)) P
  intro φ
  let ψ : TestFunctionOn (m+1) (univ : Set X) := ⟨globalizeNativeTest φ,subset_univ _⟩
  have hψ : tsupport ψ.1.toFun⊆w.room := φ.tsupport_subset
  have hSplit := (SuperquadraticCompactGreenWindow.split_weak_source
    D Dhat O hp γ a hγ ha bE hB hΓO T g K w hΓD hExterior F hF ψ hψ).2.2
  have hext :
      (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM U x) j*(gradient ψ.1.toFun x) i)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set X)]
      fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM P x) j*(gradient ψ.1.toFun x) i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ho hGrad] with x hx
    rw [hx]
  have hint :
      (fun x => ⟪wkpGradientCLM U x,fluxDerivative p (γ x) (a x) (gradient ψ.1.toFun x)⟫_ℝ)
        =ᵐ[domainMeasure D.carrier]
      fun x => ⟪wkpGradientCLM P x,fluxDerivative p (γ x) (a x) (gradient ψ.1.toFun x)⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hd hGrad] with x hx
    rw [hx]
  have hSplitU := ((congrArg₂ (fun x y : ℝ => x+y)
    (integral_congr_ae hext) (integral_congr_ae hint))).trans hSplit
  have hLocal := PalomarPaper.physical_split_source_local_matrix_integral
    D Dhat O w.room hClosure hExterior p γ a w.nativeWindow.inside A bE
    hAD hAO (CalderonN.divergenceCoeff g) hAC U F ψ hψ hSplitU
  have hAE :
      PalomarPaper.matrixPairDensity (CalderonN.divergenceCoeff g)
        (wkpGradientCLM U) (gradient ψ.1.toFun)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set X)]
      PalomarPaper.matrixPairDensity (CalderonN.divergenceCoeff g)
        (wkpGradientCLM P) (gradient ψ.1.toFun) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset w.nativeWindow.inside hGrad] with x hx
    change (wkpGradientCLM U x : X)=(wkpGradientCLM P x : X) at hx
    simp only [PalomarPaper.matrixPairDensity]
    rw [hx]
  exact ⟨hLocal.1.congr hAE,hLocal.2.1,(integral_congr_ae hAE).symm.trans hLocal.2.2⟩
end WeightedCalderon.PhysicalExterior
