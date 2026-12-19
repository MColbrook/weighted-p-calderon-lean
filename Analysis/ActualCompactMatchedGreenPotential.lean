module
public import ActualCompactMatchedKernelPotential
public import ActualCompactMatchedGreenGerm
public import ActualCompactMatchedMetricGreenGerm

/-! One selected compact kernel with both genuine Green laws and actual source
potentials. The stronger coherent-family constructor is used ONCE: no separately
chosen kernel is conjoined. Native matrix/column/window proofs and Boundary's
actual SAME-Q compact potential construction retain their attribution.
New joint-witness integration: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_compact_matched_greenGerm_with_potentials
    {m : ℕ} (hn : 3 ≤ m+1) (D0 D : SmoothBoundedDomain (m+1))
    (K0 : Set (Space (m+1))) (hK0 : IsCompact K0)
    (hKD : K0 ⊆ D.carrier)
    (hΓK : frontier (D0.carrier : Set (Space (m+1))) ⊆ K0)
    (C : MetricField (m+1)) (hC : SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K0 ⊆ V)
    (hVD : V ⊆ D.carrier) :
    let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
    let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
    (∀ F H, ⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ) →
    (∀ F, ∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ), tsupport σ.toFun ⊆ V →
      ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 D.carrier.isOpen σ u) = 0) →
    ∃ w : ActualMatchedKernelWindow D0 D C hC hA Q V,
      K0 ⊆ w.room ∧
      GreenGerm (w.room : Set (Space (m+1))) (conductivityMetricField C)
        (actualMatchedKernelFunction D C hC hA w.residual) ∧
      ∀ f : SmoothTest D.carrier, tsupport (f : Space (m+1) → ℝ) ⊆ w.room →
        ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
          v =ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
            (baseCoordCLM (Q (nativeCompactTestSource (D.carrier : Set (Space (m+1)))
              (globalizeNativeTest f))) : Space (m+1) → ℝ) ∧
          ∀ x ∈ w.room,
            Integrable (fun y => actualMatchedKernelFunction D C hC hA w.residual
              (x,y) * f y) (SobolevSpace.domainMeasure (m+1)
                (D.carrier : Set (Space (m+1)))) ∧
            (∫ y, actualMatchedKernelFunction D C hC hA w.residual (x,y) * f y
              ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) = v x := by
  dsimp only
  intro hSymR hR
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) :=
    D.geometricAtlas
  let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q
  obtain ⟨η,ψ,V0,V1,h0,h1,hKN,h10,h0V,hηV,hηone,hψ0,hψone,
      hηrange,hψrange,A,hImage,hKs,hKsym,hRep,hColumn,hPotential⟩ :=
    exists_actual_compact_matched_kernel_with_potentials
      D C hC hA Q hSymR K0 hK0 V hV hKV hVD hR
  let K := coherentImageKernelWord (baseCoordCLM.comp R) A [] []
  let N : Opens (Space (m+1)) := ⟨V1,h1⟩
  have hND : N ≤ D.carrier := h10.trans (h0V.trans hVD)
  have hNV : (N : Set (Space (m+1))) ⊆ V := h10.trans h0V
  have hSmooth : ContDiffOn ℝ ∞ (actualMatchedKernelFunction D C hC hA K)
      (OffDiagonal (N : Set (Space (m+1)))) := by
    have hp := (actualMatrixSourceKernel_properties D C hC hA
      (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)).1
    apply (hp.mono ?_).add (hKs.mono ?_)
    · intro z hz
      exact ⟨hND hz.1,hND hz.2.1,hz.2.2⟩
    · intro z hz
      exact ⟨subset_closure (hND hz.1),subset_closure (hND hz.2.1)⟩
  have hFun := matchedSourceKernelDistribution_apply D C hC hA K N hND hKs
  have hSym := matchedSourceKernelDistribution_swap D C hC hA K N hND hKs hKsym
  have hFirst := matchedSourceKernelDistribution_first_variable_point_source
    D C hC hA R V hR ψ N hND hNV hψone K hKs hRep
  have hRead := matchedSourceKernelDistribution_tensor_actual_source
    D C hC hA Q ψ N hND hψone K hKs hRep
  let w : ActualMatchedKernelWindow D0 D C hC hA Q V :=
    ⟨N,hND,hΓK.trans hKN,hNV,K,hKs,hKsym,hSmooth,hFun,hSym,hFirst,hRead⟩
  refine ⟨w,hKN,?_,?_⟩
  · exact actual_matrix_native_plus_residual_greenGerm hn D C hC hA N hND K hKs hKsym
      hColumn
  · intro f hf
    exact hPotential f hf

end WeightedCalderon.PhysicalExterior
