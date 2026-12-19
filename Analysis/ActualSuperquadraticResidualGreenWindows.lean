module
public import ActualCompactMatchedMetricGreenPotential
public import ActualSuperquadraticCompactCoherentH10Source
public import CompactSmoothMetricExtension
public import ActualCompactMatchedMetricGreenGerm
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry
/-! Strengthening retaining the ACTUAL residual symmetry and ALL cutoff-H01
homogeneity proved internally, with the SAME source/window/kernel/potentials.
Codex AI.

Genuine compact Green windows with SAME-Q compact point potentials.
The stronger coherent constructor selects ONE residual kernel for the actual
Green law AND pointwise source integral, including source support and pole.
This is a new joint-witness integration by Codex AI;
Boundary and Native potential/metric/column proofs retain attribution.

Genuine compact Green windows of the superquadratic coupled source.
For ANY compact set in the actual accessible joined metric room, the whole
original frontier is adjoined. A real globally smooth SPD metric model is
constructed, then the actual compact G/H01 source with the SAME B/M/L is chosen.
Its PROVED mixed original tensor equation gives the native residual law for
EVERY rough load and cutoff-H01 test. The actual compact Green factory then
constructs a genuine local GreenGerm for the ORIGINAL joined metric, covering
the entire prescribed compact set and frontier. No residual or Green certificate,
global interior inverse, ambient original-gradient floor or comparison tensor
is supplied. Exact G/readout witnesses are retained for later overlap proof.
Codex AI; Root compact SPD extension, actual source and
Native generic compact Green/pole laws are reused with their attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ExteriorHilbert
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff Distributions
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem exists_actual_superquadratic_compact_green_window_full_source_data
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hn : 3 ≤ m+1)
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hFront : frontier (O : Set X)=frontier (D.carrier : Set X)∪frontier (Dhat.carrier : Set X))
    (hp : 2<p) (γ : X→ℝ) (a : X→X)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set X)))
    (hne : ∀ x∈frontier (D.carrier : Set X),a x≠0)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hBsym : ∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set X)),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE u v=
        exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE v u)
    (T : Set X) (hT : IsOpen T) (hTD : T⊆Dhat.carrier)
    (hTA : T⊆exteriorAccessible D.carrier a)
    (hΓT : frontier (D.carrier : Set X)⊆T)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric T g)
    (hMatchD : ∀ x∈(D.carrier : Set X)∩T,∀ i j,
      CalderonN.divergenceCoeff g x i j=LinearizedLocal.coefficient p γ a i j x)
    (hMatchO : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈T → CalderonN.divergenceCoeff g x i j=bE i j x)
    (K : Set X) (hK : IsCompact K) (hKT : K⊆T) :
    let S := frontier (Dhat.carrier : Set X)
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let e := testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
    let hΓO : S⊆frontier (O : Set X) := by rw [hFront]; exact subset_union_right
    ∃ (δ : ℝ) (W : Set X) (hW : IsOpen W),
      0<δ ∧ (frontier (D.carrier : Set X)∪K)⊆W ∧
      IsCompact (closure W) ∧ closure W⊆exteriorAccessible D.carrier a ∧
      W⊆T ∧ W⊆Dhat.carrier ∧
      (∀ x∈(D.carrier : Set X)∩W,δ≤‖a x‖) ∧
      ∃ (G : (partialDirichletH1 O S×M.toSubmodule)→L[ℝ] HkSpaceOn (m+1) 1 (univ : Set X))
        (hG : ∀ u z,restrictCLM O.isOpen.measurableSet (subset_univ (O : Set X)) (G (u,z))=u.val),
        (∀ (Q0 : Opens X) (hQD : (Q0 : Set X)⊆D.carrier) (hQW : (Q0 : Set X)⊆W)
          (J : M.toSubmodule→L[ℝ] HkSpaceOn (m+1) 1 (Q0 : Set X)),
          (∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q0 : Set X) Q0.isOpen φ) →
          ∀ u z,restrictCLM Q0.isOpen.measurableSet (subset_univ (Q0 : Set X)) (G (u,z))=
            physicalRegularInteriorPairReadout D O Q0 S hQD M.toSubmodule J (u,z)) ∧
        ∃ (gK : CalderonN.MetricField (m+1)) (hgK : CalderonN.SmoothMetric univ gK),
          EqOn gK g W ∧
          ∃ (α : ℝ) (hA : AEUniformlyElliptic
            (w1MatrixBase (globalSmoothTensorGraph Dhat (CalderonN.divergenceCoeff gK)
              (smoothMetric_divergenceCoeff_global gK hgK) 1)) α),
            let Q := exteriorEnlargedH10Source Dhat O hΓO bE hB M.toSubmodule L G hG;
            ∃ w : ActualMatchedKernelWindow D Dhat (CalderonN.divergenceCoeff gK)
                (smoothMetric_divergenceCoeff_global gK hgK) hA Q W,
              (frontier (D.carrier : Set X)∪K)⊆w.room ∧
                CalderonN.GreenGerm (w.room : Set X) g
                  (actualMatchedKernelFunction Dhat (CalderonN.divergenceCoeff gK)
                    (smoothMetric_divergenceCoeff_global gK hgK) hA w.residual) ∧
              let A := w1MatrixBase (globalSmoothTensorGraph Dhat
                (CalderonN.divergenceCoeff gK)
                (smoothMetric_divergenceCoeff_global gK hgK) 1)
              let R := matchedPhysicalSourceResidual (Nat.succ_pos m)
                Dhat.bounded A hA Q
              (∀ F H, ⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ) ∧
              (∀ F,∀ σ : 𝓓((⊤ : Opens X),ℝ),tsupport σ.toFun⊆W →
                ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set X),
                  variableCoeffForm (multiplicationCoefficientOperator A) (R F)
                    (cutoffH10 Dhat.carrier.isOpen σ u)=0) ∧
              ∀ f : SmoothTest Dhat.carrier,tsupport (f : X→ℝ)⊆w.room →
                ∃ v : X→ℝ,ContDiffOn ℝ ∞ v (w.room : Set X) ∧
                  v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set X)]
                    (baseCoordCLM (Q (nativeCompactTestSource (Dhat.carrier : Set X)
                      (globalizeNativeTest f))) : X→ℝ) ∧
                  ∀ x∈w.room,
                    Integrable (fun y => actualMatchedKernelFunction Dhat
                      (CalderonN.divergenceCoeff gK)
                      (smoothMetric_divergenceCoeff_global gK hgK) hA w.residual (x,y)*f y)
                      (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)) ∧
                    (∫ y,actualMatchedKernelFunction Dhat (CalderonN.divergenceCoeff gK)
                      (smoothMetric_divergenceCoeff_global gK hgK) hA w.residual (x,y)*f y
                        ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X))=v x := by
  dsimp only
  let K0 := frontier (D.carrier : Set X)∪K
  have hΓc : IsCompact (frontier (D.carrier : Set X)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  have hK0 : IsCompact K0 := hΓc.union hK
  have hK0T : K0⊆T := union_subset hΓT hKT
  obtain ⟨V,gK,hV,hK0V,hVT,hgK,hModel⟩ :=
    exists_global_smoothMetric_near_compact T hT g hg K0 hK0 hK0T
  obtain ⟨δ,W,hW,hδ,hK0W,_hΓW,hWc,hWA,hWV,hBand,G,hG,_hWeight,hRead,hSolve⟩ :=
    exists_actual_superquadratic_compact_coherent_enlarged_H10_source
      D Dhat O hClosure hExterior hFront hp γ a hγ ha hne
        V hV K0 hK0 subset_union_left (hK0T.trans hTA) hK0V (hK0T.trans hTD)
  have hWT : W⊆T := (hWV.trans inter_subset_left).trans hVT
  have hWD : W⊆Dhat.carrier := hWV.trans inter_subset_right
  have hModelW : EqOn gK g W := hModel.mono (hWV.trans inter_subset_left)
  let C := CalderonN.divergenceCoeff gK
  have hC : CalderonN.SmoothMetric univ C := smoothMetric_divergenceCoeff_global gK hgK
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic Dhat C hC 1
  change AEUniformlyElliptic A α at hA
  let S := frontier (Dhat.carrier : Set X)
  let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
  let L := actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O S
  have hΓO : S⊆frontier (O : Set X) := by rw [hFront]; exact subset_union_right
  let Q := exteriorEnlargedH10Source Dhat O hΓO bE hB M.toSubmodule L G hG
  have hChosen := hSolve bE hB
  have hSymQ : ∀ F H,⟪baseCoordCLM (Q F),H⟫_ℝ=⟪F,baseCoordCLM (Q H)⟫_ℝ :=
    hChosen.1 hBsym
  have hRep (i j : Fin (m+1)) :
      (A i j : X→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set X)]
        fun x => C x i j :=
    globalSmoothTensorGraph_base_ae Dhat C hC 1 i j
  have hDDhat : (D.carrier : Set X)⊆Dhat.carrier := subset_closure.trans hClosure
  have hODhat : (O : Set X)⊆Dhat.carrier := by rw [hExterior]; exact sdiff_subset
  have hAD (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set X),
        x∈W → A i j x=LinearizedLocal.coefficient p γ a i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDDhat (hRep i j),
      ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD hxW
    have hVal := hModelW hxW
    have hm := hMatchD x ⟨hxD,hWT hxW⟩ i j
    have hCoef : C x i j=LinearizedLocal.coefficient p γ a i j x := by
      simpa only [C,CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! hm
    exact hx.trans hCoef
  have hAO (i j : Fin (m+1)) :
      ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
        x∈W → A i j x=bE i j x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hODhat (hRep i j),
      hMatchO i j] with x hx ho hxW
    have hVal := hModelW hxW
    have hm := ho (hWT hxW)
    have hCoef : C x i j=bE i j x := by
      simpa only [C,CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! hm
    exact hx.trans hCoef
  have hR : ∀ F,∀ σ : 𝓓((⊤ : Opens X),ℝ),tsupport σ.toFun⊆W →
      ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set X),
        variableCoeffForm (multiplicationCoefficientOperator A)
          (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q F)
          (cutoffH10 Dhat.carrier.isOpen σ u)=0 := by
    intro F σ hσ u
    exact matchedPhysicalSourceResidual_homogeneous_collar D Dhat O hClosure hExterior
      p γ a W hWD A hA bE hAD hAO Q
      (fun F φ hφ => (hChosen.2 F φ hφ).2.2) F σ hσ u
  have hSymR : ∀ F H,
      ⟪baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q F),H⟫_ℝ=
      ⟪F,baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q H)⟫_ℝ :=
    matchedPhysicalSourceResidual_selfadjoint (Nat.succ_pos m) Dhat.bounded A hA
      (smoothTensor_native_matrix_symmetric Dhat C hC) Q hSymQ
  obtain ⟨w,hK0Room,hGreen,hPotential⟩ :=
    exists_actual_compact_matched_metric_greenGerm_with_potentials
    hn D Dhat K0 hK0 (hK0T.trans hTD) subset_union_left
      gK hgK hA Q W hW hK0W hWD hSymR hR
  have hgRoom : CalderonN.SmoothMetric (w.room : Set X) gK :=
    ⟨fun i j => (hgK.1 i j).mono (subset_univ _),fun x _hx => hgK.2 x (mem_univ x)⟩
  have hGreenT : CalderonN.GreenGerm (w.room : Set X) g
      (actualMatchedKernelFunction Dhat C hC hA w.residual) :=
    CalderonN.GreenGerm.restrict_congr_metric w.room.isOpen w.room.isOpen
      (subset_refl _) hgRoom (hModelW.mono w.room_inside) hGreen
  exact ⟨δ,W,hW,hδ,hK0W,hWc,hWA,hWT,hWD,hBand,G,hG,hRead,
    gK,hgK,hModelW,α,hA,w,hK0Room,hGreenT,hSymR,hR,hPotential⟩

end WeightedCalderon.PhysicalExterior
