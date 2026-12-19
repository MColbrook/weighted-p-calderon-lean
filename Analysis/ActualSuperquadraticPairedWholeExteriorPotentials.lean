module
public import ActualPairedSuperquadraticMetricL2Source
public import ActualSuperquadraticWholeExteriorJoinedGreen
public import ActualSuperquadraticPairedJoinedKernelCovariance
public import ActualSuperquadraticPatchedKernelPotentialWindow
import Mathlib.Tactic
/-! ORIGINAL actual quadratic DATA compare the WHOLE exterior H1 graphs of
two SAME selected enlarged H01 sources on different physical exterior rooms.
The actual G_i/M_i/L_i and actual source extensions remain EXPLICIT. The
metric-L2 T/N_i are constructed and fixed before ALL loads, and each selected
G_i's true exterior graph is used without substituting a local inverse.
This auxiliary adapter retains actual gluing G_i/he_i; the real measured
Green factories construct these witnesses in the final source assembly.
Codex AI; attributed actual DATA/metric-source
comparison and genuine enlarged H01 supported-source reading reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ExteriorHilbert WeightedCalderon.SuperquadraticSource
open SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.ConductivityMetric WeightedCalderon.Accessibility
open MeasureTheory Set Filter TopologicalSpace
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_superquadratic_paired_whole_exterior_green_distributions_with_potentials
    (D Dhat₁ Dhat₂ : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),a₁ x ≠ 0)
    (hne₂ : ∀ x ∈ frontier (D.carrier : Set (Space (m+1))),a₂ x ≠ 0)
    (hDATA : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁=
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (E : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.source]
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) E.target]
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hΓhat₁ : frontier (Dhat₁.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓhat₂ : frontier (Dhat₂.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hO₁ : E.source⊆Dhat₁.carrier) (hO₂ : E.target⊆Dhat₂.carrier)
    (hΓS : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.source)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆frontier E.target)
    (hFix : EqOn E id (frontier (D.carrier : Set (Space (m+1)))))
    (J : partialDirichletH1 ⟨E.target,E.open_target⟩ (frontier (Dhat₂.carrier : Set (Space (m+1)))) ≃L[ℝ]
      partialDirichletH1 ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))))
    (hJ : ∀ u,(J u : H1SpaceOn (m+1) E.source)=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget u.val)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (A₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.source)
    (A₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ E.target)
    (hRep₁ : ∀ i j,(A₁ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.source] (fun x => divergenceCoeff g₁ x i j))
    (hRep₂ : ∀ i j,(A₂ i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) E.target] (fun x => divergenceCoeff g₂ x i j))
    (hB₁ : IsCoercive (exteriorMatrixForm ⟨E.source,E.open_source⟩ (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁))

    (hB₂ : IsCoercive (exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂))
    (hBsym₁ : ∀ u v,exteriorMatrixForm ⟨E.source,E.open_source⟩
      (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁ u v =
      exteriorMatrixForm ⟨E.source,E.open_source⟩
        (frontier (Dhat₁.carrier : Set (Space (m+1)))) A₁ v u)
    (hBsym₂ : ∀ u v,exteriorMatrixForm ⟨E.target,E.open_target⟩
      (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂ u v =
      exteriorMatrixForm ⟨E.target,E.open_target⟩
        (frontier (Dhat₂.carrier : Set (Space (m+1)))) A₂ v u)
    (hn : 3 ≤ m+1)
    (hClosure₁ : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat₁.carrier)
    (hClosure₂ : closure (D.carrier : Set (Space (m+1))) ⊆ Dhat₂.carrier)
    (hExterior₁ : E.source = (Dhat₁.carrier : Set (Space (m+1))) \ closure D.carrier)
    (hExterior₂ : E.target = (Dhat₂.carrier : Set (Space (m+1))) \ closure D.carrier)
    (hFront₁ : frontier E.source = frontier (D.carrier : Set (Space (m+1))) ∪
      frontier (Dhat₁.carrier : Set (Space (m+1))))
    (hFront₂ : frontier E.target = frontier (D.carrier : Set (Space (m+1))) ∪
      frontier (Dhat₂.carrier : Set (Space (m+1))))
    (haR₁ : ContDiffOn ℝ ∞ a₁ (boundaryJoinedRegular D.carrier a₁
      (frontier (D.carrier : Set (Space (m+1))))))
    (haR₂ : ContDiffOn ℝ ∞ a₂ (boundaryJoinedRegular D.carrier a₂
      (frontier (D.carrier : Set (Space (m+1))))))
    (N₁ N₂ : Set (Space (m+1))) (hN₁ : IsOpen N₁) (hN₂ : IsOpen N₂)
    (hΓN₁ : frontier (D.carrier : Set (Space (m+1))) ⊆ N₁)
    (hΓN₂ : frontier (D.carrier : Set (Space (m+1))) ⊆ N₂)
    (hON₁ : E.source ⊆ N₁) (hON₂ : E.target ⊆ N₂)
    (hMatch₁ : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N₁,∀ i j,
      divergenceCoeff g₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x)
    (hMatch₂ : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ N₂,∀ i j,
      divergenceCoeff g₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x)
    :
    ∃ (T₁ : Set (Space (m+1))) (GJ₁ : MetricField (m+1))
      (hT₁ : IsOpen T₁) (hgJ₁ : SmoothMetric T₁ GJ₁)
      (T₂ : Set (Space (m+1))) (GJ₂ : MetricField (m+1))
      (hT₂ : IsOpen T₂) (hgJ₂ : SmoothMetric T₂ GJ₂),
      E.source ⊆ T₁ ∧ E.target ⊆ T₂ ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ T₁ ∧
      frontier (D.carrier : Set (Space (m+1))) ⊆ T₂ ∧
      boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₁ ∧
      boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1)))) ⊆ T₂ ∧
      T₁ ⊆ Dhat₁.carrier ∧ T₂ ⊆ Dhat₂.carrier ∧
      T₁ ⊆ exteriorAccessible D.carrier a₁ ∧
      T₂ ⊆ exteriorAccessible D.carrier a₂ ∧
      EqOn GJ₁ g₁ N₁ ∧ EqOn GJ₂ g₂ N₂ ∧
      EqOn GJ₁ (linearizedMetric p γ₁ a₁)
        (boundaryJoinedRegular D.carrier a₁ (frontier (D.carrier : Set (Space (m+1))))) ∧
      EqOn GJ₂ (linearizedMetric p γ₂ a₂)
        (boundaryJoinedRegular D.carrier a₂ (frontier (D.carrier : Set (Space (m+1))))) ∧
      ∃ H₁ H₂ : (Space (m+1))×(Space (m+1))→ℝ,
        ((∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₁ →
        Nonempty (SuperquadraticCompactGreenWindow D Dhat₁ ⟨E.source,E.open_source⟩ hp γ₁ a₁ hγ₁ ha₁ A₁ hB₁ hΓhat₁ T₁ GJ₁ K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D Dhat₁ ⟨E.source,E.open_source⟩ hp γ₁ a₁ hγ₁ ha₁ A₁ hB₁ hΓhat₁ T₁ GJ₁ K,
          EqOn H₁ w.kernel (CalderonN.OffDiagonal (w.room : Set (Space (m+1))))) ∧
    let S : Opens (Space (m+1)) := ⟨T₁,hT₁⟩
    let D := actualMetricGreenKernelDistribution S GJ₁ H₁
    GreenGerm T₁ GJ₁ H₁ ∧ LocallyIntegrableOn H₁ (T₁ ×ˢ T₁) volume ∧
    Measurable H₁ ∧ (∀ x y, H₁ (x,y) = H₁ (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T₁ → H₁ q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : (Space (m+1)) × (Space (m+1)) =>
        Ψ z * (chartVolume GJ₁ z.1 * H₁ z * chartVolume GJ₁ z.2))
        ((volume.restrict T₁).prod (volume.restrict T₁)) ∧
      D Ψ = ∫ z : (Space (m+1)) × (Space (m+1)),
        Ψ z * (chartVolume GJ₁ z.1 * H₁ z * chartVolume GJ₁ z.2)
        ∂((volume.restrict T₁).prod (volume.restrict T₁))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₁ hgJ₁ Ψ) =
        ∫ x, Ψ (x,x) * chartVolume GJ₁ x ∂volume.restrict T₁) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₁ hgJ₁
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume GJ₁ x ∂volume.restrict T₁) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : (Space (m+1)) × (Space (m+1)) => chartVolume GJ₁ z.1 * H₁ z * chartVolume GJ₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set ((Space (m+1)) × (Space (m+1))))) ⊤) ∧
        ((∀ (K : Set (Space (m+1))),IsCompact K → K⊆T₂ →
        Nonempty (SuperquadraticCompactGreenWindow D Dhat₂ ⟨E.target,E.open_target⟩ hp γ₂ a₂ hγ₂ ha₂ A₂ hB₂ hΓhat₂ T₂ GJ₂ K) ∧
        ∀ w : SuperquadraticCompactGreenWindow D Dhat₂ ⟨E.target,E.open_target⟩ hp γ₂ a₂ hγ₂ ha₂ A₂ hB₂ hΓhat₂ T₂ GJ₂ K,
          EqOn H₂ w.kernel (CalderonN.OffDiagonal (w.room : Set (Space (m+1))))) ∧
    let S : Opens (Space (m+1)) := ⟨T₂,hT₂⟩
    let D := actualMetricGreenKernelDistribution S GJ₂ H₂
    GreenGerm T₂ GJ₂ H₂ ∧ LocallyIntegrableOn H₂ (T₂ ×ˢ T₂) volume ∧
    Measurable H₂ ∧ (∀ x y, H₂ (x,y) = H₂ (y,x)) ∧
    (∀ q, q ∉ OffDiagonal T₂ → H₂ q = 0) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      Integrable (fun z : (Space (m+1)) × (Space (m+1)) =>
        Ψ z * (chartVolume GJ₂ z.1 * H₂ z * chartVolume GJ₂ z.2))
        ((volume.restrict T₂).prod (volume.restrict T₂)) ∧
      D Ψ = ∫ z : (Space (m+1)) × (Space (m+1)),
        Ψ z * (chartVolume GJ₂ z.1 * H₂ z * chartVolume GJ₂ z.2)
        ∂((volume.restrict T₂).prod (volume.restrict T₂))) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D Ψ = D (nativeProductTestSwap S S Ψ)) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₂ hgJ₂ Ψ) =
        ∫ x, Ψ (x,x) * chartVolume GJ₂ x ∂volume.restrict T₂) ∧
    (∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      D (nativeProductTestSwap S S
        (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S GJ₂ hgJ₂
          (nativeProductTestSwap S S Ψ))) =
        ∫ x, Ψ (x,x) * chartVolume GJ₂ x ∂volume.restrict T₂) ∧
    D.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : (Space (m+1)) × (Space (m+1)) => chartVolume GJ₂ z.1 * H₂ z * chartVolume GJ₂ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set ((Space (m+1)) × (Space (m+1))))) ⊤) ∧

        (∀ K : Set (Space (m+1)),IsCompact K → K⊆T₁ →
          ∃ w : SuperquadraticCompactGreenWindow D Dhat₁
            ⟨E.source,E.open_source⟩ hp
            γ₁ a₁ hγ₁ ha₁ A₁ hB₁ hΓhat₁ T₁ GJ₁ K,
            ∀ f : SmoothTest Dhat₁.carrier,tsupport (f : Space (m+1)→ℝ)⊆w.room →
              ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
                v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
                  (baseCoordCLM (w.source (nativeCompactTestSource
                    (Dhat₁.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
                ∀ x∈w.room,Integrable (fun y => H₁ (x,y)*f y)
                  (SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1)))) ∧
                  (∫ y,H₁ (x,y)*f y
                    ∂SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1))))=v x) ∧
        (∀ K : Set (Space (m+1)),IsCompact K → K⊆T₂ →
          ∃ w : SuperquadraticCompactGreenWindow D Dhat₂
            ⟨E.target,E.open_target⟩ hp
            γ₂ a₂ hγ₂ ha₂ A₂ hB₂ hΓhat₂ T₂ GJ₂ K,
            ∀ f : SmoothTest Dhat₂.carrier,tsupport (f : Space (m+1)→ℝ)⊆w.room →
              ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
                v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
                  (baseCoordCLM (w.source (nativeCompactTestSource
                    (Dhat₂.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
                ∀ x∈w.room,Integrable (fun y => H₂ (x,y)*f y)
                  (SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1)))) ∧
                  (∫ y,H₂ (x,y)*f y
                    ∂SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1))))=v x) ∧
        (∀ x y,x ∈ E.source → y ∈ E.source → x≠y → H₁ (x,y)=H₂ (E x,E y)) := by
  obtain ⟨T₁,GJ₁,hT₁,hOT₁,hΓT₁,hRT₁,hTD₁,hTA₁,hTN₁,hgJ₁,hGN₁,hGR₁,hInterior₁⟩ :=
    exists_actual_weighted_whole_exterior_joined_metric_room
      D Dhat₁ ⟨E.source,E.open_source⟩ hn (by linarith) hClosure₁ hExterior₁
      γ₁ a₁ hγ₁ ha₁ hne₁ haR₁ N₁ hN₁ hΓN₁ hON₁ g₁ hg₁ hMatch₁
  obtain ⟨T₂,GJ₂,hT₂,hOT₂,hΓT₂,hRT₂,hTD₂,hTA₂,hTN₂,hgJ₂,hGN₂,hGR₂,hInterior₂⟩ :=
    exists_actual_weighted_whole_exterior_joined_metric_room
      D Dhat₂ ⟨E.target,E.open_target⟩ hn (by linarith) hClosure₂ hExterior₂
      γ₂ a₂ hγ₂ ha₂ hne₂ haR₂ N₂ hN₂ hΓN₂ hON₂ g₂ hg₂ hMatch₂
  have hExterior₁' : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) E.source,
      x ∈ T₁ → divergenceCoeff GJ₁ x i j=A₁ i j x := by
    intro i j
    filter_upwards [hRep₁ i j,ae_restrict_mem E.open_source.measurableSet] with x hx hxO hxT
    have hVal := hGN₁ (hON₁ hxO)
    simpa only [divergenceCoeff,chartVolume,hVal] using! hx.symm
  have hExterior₂' : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) E.target,
      x ∈ T₂ → divergenceCoeff GJ₂ x i j=A₂ i j x := by
    intro i j
    filter_upwards [hRep₂ i j,ae_restrict_mem E.open_target.measurableSet] with x hx hxO hxT
    have hVal := hGN₂ (hON₂ hxO)
    simpa only [divergenceCoeff,chartVolume,hVal] using! hx.symm
  obtain ⟨H₁,hFam₁,hFull₁⟩ := exists_actual_superquadratic_joined_green_distribution
    D Dhat₁ ⟨E.source,E.open_source⟩ hn hClosure₁ hExterior₁ hFront₁
    hp γ₁ a₁ hγ₁ ha₁ hne₁ A₁ hB₁ hBsym₁
    T₁ hT₁ hTD₁ hTA₁ hΓT₁ GJ₁ hgJ₁ hInterior₁ hExterior₁'
  obtain ⟨H₂,hFam₂,hFull₂⟩ := exists_actual_superquadratic_joined_green_distribution
    D Dhat₂ ⟨E.target,E.open_target⟩ hn hClosure₂ hExterior₂ hFront₂
    hp γ₂ a₂ hγ₂ ha₂ hne₂ A₂ hB₂ hBsym₂
    T₂ hT₂ hTD₂ hTA₂ hΓT₂ GJ₂ hgJ₂ hInterior₂ hExterior₂'
  have hPointFam₁ : (∀ K : Set (Space (m+1)),IsCompact K → K⊆T₁ →
          ∃ w : SuperquadraticCompactGreenWindow D Dhat₁
            ⟨E.source,E.open_source⟩ hp
            γ₁ a₁ hγ₁ ha₁ A₁ hB₁ hΓhat₁ T₁ GJ₁ K,
            ∀ f : SmoothTest Dhat₁.carrier,tsupport (f : Space (m+1)→ℝ)⊆w.room →
              ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
                v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
                  (baseCoordCLM (w.source (nativeCompactTestSource
                    (Dhat₁.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
                ∀ x∈w.room,Integrable (fun y => H₁ (x,y)*f y)
                  (SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1)))) ∧
                  (∫ y,H₁ (x,y)*f y
                    ∂SobolevSpace.domainMeasure (m+1) (Dhat₁.carrier : Set (Space (m+1))))=v x) := by
    intro K hK hKT
    obtain ⟨w,_hSym,_hLocal,hPotential⟩ :=
      exists_actual_superquadratic_green_window_with_patched_potentials
        D Dhat₁ ⟨E.source,E.open_source⟩ hn hClosure₁ hExterior₁ hFront₁
        hp γ₁ a₁ hγ₁ ha₁ hne₁ A₁ hB₁ hBsym₁
        T₁ hT₁ hTD₁ hTA₁ hΓT₁ GJ₁ hgJ₁ hInterior₁ hExterior₁' K hK hKT H₁
        (hFam₁ K hK hKT).2
    exact ⟨w,hPotential⟩
  have hPointFam₂ : (∀ K : Set (Space (m+1)),IsCompact K → K⊆T₂ →
          ∃ w : SuperquadraticCompactGreenWindow D Dhat₂
            ⟨E.target,E.open_target⟩ hp
            γ₂ a₂ hγ₂ ha₂ A₂ hB₂ hΓhat₂ T₂ GJ₂ K,
            ∀ f : SmoothTest Dhat₂.carrier,tsupport (f : Space (m+1)→ℝ)⊆w.room →
              ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
                v=ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
                  (baseCoordCLM (w.source (nativeCompactTestSource
                    (Dhat₂.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
                ∀ x∈w.room,Integrable (fun y => H₂ (x,y)*f y)
                  (SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1)))) ∧
                  (∫ y,H₂ (x,y)*f y
                    ∂SobolevSpace.domainMeasure (m+1) (Dhat₂.carrier : Set (Space (m+1))))=v x) := by
    intro K hK hKT
    obtain ⟨w,_hSym,_hLocal,hPotential⟩ :=
      exists_actual_superquadratic_green_window_with_patched_potentials
        D Dhat₂ ⟨E.target,E.open_target⟩ hn hClosure₂ hExterior₂ hFront₂
        hp γ₂ a₂ hγ₂ ha₂ hne₂ A₂ hB₂ hBsym₂
        T₂ hT₂ hTD₂ hTA₂ hΓT₂ GJ₂ hgJ₂ hInterior₂ hExterior₂' K hK hKT H₂
        (hFam₂ K hK hKT).2
    exact ⟨w,hPotential⟩
  refine ⟨T₁,GJ₁,hT₁,hgJ₁,T₂,GJ₂,hT₂,hgJ₂,hOT₁,hOT₂,hΓT₁,hΓT₂,hRT₁,hRT₂,
    hTD₁,hTD₂,hTA₁,hTA₂,hGN₁,hGN₂,hGR₁,hGR₂,H₁,H₂,⟨hFam₁,hFull₁⟩,⟨hFam₂,hFull₂⟩,hPointFam₁,hPointFam₂,?_⟩
  exact actual_superquadratic_paired_joined_kernels_agree
    D Dhat₁ Dhat₂ hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hDATA
    E hE hEi hTarget hΓhat₁ hΓhat₂ hO₁ hO₂ hΓS hΓT hFix J hJ
    g₁ g₂ hg₁ hg₂ hMetric A₁ A₂ hRep₁ hRep₂ hB₁ hB₂ hBsym₁ hBsym₂
    hn hClosure₁ hClosure₂ hExterior₁ hExterior₂ hFront₁ hFront₂ hne₁ hne₂
    T₁ T₂ hT₁ hT₂ hTD₁ hTD₂ hTA₁ hTA₂ hΓT₁ hΓT₂ hOT₁ hOT₂
    GJ₁ GJ₂ hgJ₁ hgJ₂ hInterior₁ hInterior₂ hExterior₁' hExterior₂' H₁ H₂
    (fun K hK hKT => (hFam₁ K hK hKT).2)
    (fun K hK hKT => (hFam₂ K hK hKT).2)

end WeightedCalderon.PhysicalExterior
