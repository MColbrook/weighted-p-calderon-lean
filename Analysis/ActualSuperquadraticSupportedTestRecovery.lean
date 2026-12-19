module
public import ActualSuperquadraticCutoffVariation
public import PhysicalInterfaceExactRecovery
public import GlobalPhysicalInterfaceTests

/-! A physical test supported where the SAME constructed cutoff is one
is recovered on the WHOLE enlarged domain, not only the collar window.
The very same actual completion variation retains its weighted identity.
This enables genuine full-domain forcing for subsequent Green initialization.
Codex AI; real H01 cutoff recovery, physical trace
and the proved actual null-interface graph assembly are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_superquadratic_supported_interface_test_recovery
    (D Dhat : SmoothBoundedDomain (m+1)) (O W : Opens (Space (m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    (hΓO : frontier (D.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1))))
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hW : (W : Set (Space (m+1)))⊆Dhat.carrier)
    (hp : 2<p) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      HkSpaceOn (m+1) 1 V)
    (hi : let b := actualContinuousSourceBounds D p γ a hγ ha
      ∀ ψ : SmoothTest D.carrier,
        I (testEmbedding D b.upper hp b.upper_nonneg γ a b.weight_measurable
          b.weight_nonneg b.weight_upper b.field_memLp ψ)=testRestriction D V hV ψ)
    (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχV : tsupport χ⊆V)
    (hone : EqOn χ (fun _ => 1) (W : Set (Space (m+1))))
    (T : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (hT : ∀ z,
      (wkpBaseCoordinateCLM (T z : HkSpaceOn (m+1) 1
        (D.carrier : Set (Space (m+1)))) : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => χ x*wkpBaseCoordinateCLM (I z) x)
    (G : (partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1))))) ×
        (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
    (hG : ∀ u z,
      restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (Space (m+1))))
          (G (u,z)) = u.val ∧
      restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set (Space (m+1)))) (G (u,z)) =
        compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
          (physicalHilbertLifting D
            (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) u)) +
          (T z : HkSpaceOn (m+1) 1 (D.carrier : Set (Space (m+1)))))
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun⊆W) :
    ∃ (w : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))))
      (z : (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule),
      w.val = globalTestFunctionToDomainW1pLinear
        (m := m) (Ω := (O : Set (Space (m+1)))) (2 : ENNReal) φ ∧
      actualSuperquadraticBoundaryLift D hp γ a hγ ha
          (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) w) +
          z.val =
        actualSuperquadraticGradient D hp γ a hγ ha
          (restrictCLM D.carrier.isOpen.measurableSet
            (subset_univ (D.carrier : Set (Space (m+1))))
            (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) ∧
      restrictCLM Dhat.carrier.isOpen.measurableSet
          (subset_univ (Dhat.carrier : Set (Space (m+1))))
          (G (w,z)) =
        restrictCLM Dhat.carrier.isOpen.measurableSet
          (subset_univ (Dhat.carrier : Set (Space (m+1))))
          (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ) := by
  have hφDh := hφ.trans hW
  let w : partialDirichletH1 O (frontier (Dhat.carrier : Set (Space (m+1)))) :=
    ⟨_,globalTest_mem_partialDirichlet_of_support Dhat O φ hφDh⟩
  have htrace := physicalTrace_innerFractional_global D O hΓO
    (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)
  obtain ⟨z,hz,hcut⟩ := exists_actual_superquadratic_H1_cutoff_variation
    D hp γ a hγ ha V hV I hi χ hχ hχc hχV T hT
    (exteriorInnerTrace D O (frontier (Dhat.carrier : Set (Space (m+1)))) w)
    (restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (Space (m+1))))
      (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)) htrace
  refine ⟨w,z,rfl,hz,?_⟩
  have hcutφ := physicalSupportedTestCutoff_eq D χ hχ hχc
    (W : Set (Space (m+1))) hone φ hφ
  exact physicalInterfaceExactGraphRecovery D Dhat O hExterior
    (G (w,z)) (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)
    ((hG w z).2.trans (hcut.trans hcutφ)) (hG w z).1

end WeightedCalderon.PhysicalExterior
