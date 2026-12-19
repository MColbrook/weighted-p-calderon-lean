module
public import CollarKernelColumnEquation
public import MatrixCompactTestInverse

/-! The actual ALL-cutoff-H01 collar law forces the literal compact
matrix-source pairing of every cut-off residual to vanish. The actual
cutoff plateau, true native H1 compact-test IBP and genuine graph/source
representatives derive this identity; no residual distribution equation
or test-source certificate is assumed. Codex AI;
attributed native cutoff locality, matrix test IBP and graph proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_residual_cutoff_compact_matrix_source_pairing_zero
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1)))
    (hR : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆V → ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
        (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1))) (R F)
          (cutoffH10 D.carrier.isOpen σ u)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hN : IsOpen N) (hNV : N⊆V)
    (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (φ : SmoothTest D.carrier) (hφ : tsupport (φ : Space (m+1) → ℝ)⊆N) :
    ⟪compactTestSource D.carrier D.bounded
        (matrixTestOperator (fun i j x => C x i j)
          (fun i j => contDiffOn_univ.mp (hC.1 i j)) D.carrier φ),
      baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R F))⟫_ℝ=0 := by
  let a := fun i j x => C x i j
  let ha := fun i j => contDiffOn_univ.mp (hC.1 i j)
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  let probe : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))) :=
    ⟨globalizeNativeTest φ,φ.tsupport_subset⟩
  have hzero := native_cutoff_homogeneous_on_actual_plateau D A (R F) V
    (hR F) ψ N hN hNV hψone probe hφ
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A)
    (cutoffH10 D.carrier.isOpen ψ (R F)).val (nativeTestH10 D.carrier φ)=0 at hzero
  have hs : ∀ i j x,a i j x=a j i x := by
    intro i j x
    simpa only [a,star_trivial] using
      (hC.2 x (mem_univ x)).isHermitian.apply j i
  have hi := nativeH1_matrixTest_pairing D.carrier A a ha hs
    (fun i j => globalSmoothTensorGraph_base_ae D C hC 1 i j)
    (cutoffH10 D.carrier.isOpen ψ (R F)).val φ
  rw [←nativeCompactTestSource_eq_compactTestSource D
    (matrixTestOperator a ha D.carrier φ)]
  change ⟪matrixOperatorSource D.carrier a ha φ,
    baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R F))⟫_ℝ=0
  rw [real_inner_comm]
  exact hi.symm.trans hzero

end WeightedCalderon.PhysicalExterior
