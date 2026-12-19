module
public import production_contract_full.LocalGreenGaugeVocabulary
public import FullPaperMatrixSourceBridge
public import RootFirstVariableMetricPointwise
public import NativeProductTestSwap
public import NativeLocalGreenJets
public import NativePairedGreenCoordinatesCorollary
public import NativeLocalMetricContinuation
public import GreenJetStatements
/-! Literal interoperability for the Mathlib-only local Green vocabulary.
Codex AI. Coordinate and symmetric-jet formulas
reuse pinned OpenAICalderon BSD-3; native LF construction and earlier checked
Green proofs are attributed to their source modules. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem coordinateAxis_eq_source {n : ℕ} (i : Fin n) :
    coordinateAxis i = CalderonN.axis i := rfl

theorem coordinateDerivative_eq_source {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (f : Space n→E) (x : Space n) :
    coordinateDerivative i f x = CalderonN.coordDeriv i f x := rfl

theorem metricChristoffel_eq_source {n : ℕ} (g : MatrixField n)
    (x : Space n) (k i j : Fin n) :
    metricChristoffel g x k i j = CalderonN.christoffel g x k i j := rfl

theorem coordinateMetricLaplace_eq_source {n : ℕ} (g : MatrixField n)
    (u : Space n→ℝ) (x : Space n) :
    coordinateMetricLaplace g u x = CalderonN.laplace g u x := rfl

theorem coordinateHessian_eq_source {n : ℕ} (u : Space n→ℝ) (x : Space n) :
    coordinateHessian u x = CalderonN.hessian u x := rfl

theorem metricPair_eq_source {n : ℕ} (g : MatrixField n) (x u v : Space n) :
    metricPair g x u v = CalderonN.metricPair g x u v := rfl

theorem harmonic_iff_source {n : ℕ} (U : Set (Space n)) (g : MatrixField n)
    (u : Space n→ℝ) : Harmonic U g u ↔ CalderonN.Harmonic U g u := Iff.rfl

theorem harmonicCoordinates_iff_source {n : ℕ} (U : Set (Space n))
    (g : MatrixField n) :
    HarmonicCoordinates U g ↔ CalderonN.HarmonicCoordinates U g := Iff.rfl

theorem greenGerm_iff_source {n : ℕ} (U : Set (Space n))
    (g : MatrixField n) (G : Space n×Space n→ℝ) :
    GreenGerm U g G ↔ CalderonN.GreenGerm U g G := Iff.rfl

theorem coordinateJacobian_eq_source {n : ℕ} [NeZero n]
    (F : Space n→Space n) (x : Space n) (hF : DifferentiableAt ℝ F x) :
    coordinateJacobian F x = CalderonN.coordinateJacobian F x := by
  ext i j
  change fderiv ℝ (fun y => F y i) x (CalderonN.axis j) =
    CalderonN.coordinateMatrix (fderiv ℝ F x) i j
  rw [CalderonN.coordinateMatrix_apply]
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
  change HasFDerivAt (fun y => F y i) _ x at hi
  rw [hi.fderiv]
  rfl

theorem metricPullback_eq_source_at {n : ℕ} [NeZero n]
    (g : MatrixField n) (F : Space n→Space n) (x : Space n)
    (hF : DifferentiableAt ℝ F x) :
    metricPullback g F x = CalderonN.pullbackMetric g F x := by
  unfold metricPullback CalderonN.pullbackMetric
  rw [coordinateJacobian_eq_source F x hF]

theorem metricPullback_eq_source_on {n : ℕ} [NeZero n]
    (U : Set (Space n)) (hU : IsOpen U)
    (g : MatrixField n) (F : Space n→Space n)
    (hF : ContDiffOn ℝ ∞ F U) :
    EqOn (metricPullback g F) (CalderonN.pullbackMetric g F) U := by
  intro x hx
  exact metricPullback_eq_source_at g F x
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))

theorem linearizedMetric_eq_source {n : ℕ} (p : ℝ)
    (γ : Space n→ℝ) (a : Space n→Space n) :
    linearizedMetric p γ a =
      WeightedCalderon.ConductivityMetric.linearizedMetric p γ a := by
  unfold linearizedMetric WeightedCalderon.ConductivityMetric.linearizedMetric
  rw [linearizedConductivity_eq_source,conductivityMetric_eq_source]

theorem offDiagonalDomain_eq_source {n : ℕ} (S : Opens (Space n)) :
    offDiagonalDomain S = nativeOffDiagonalDomain S := rfl

theorem productTestSwap_eq_source {n : ℕ} (S : Opens (Space n))
    (Ψ : ProductTest S) :
    productTestSwap S Ψ = nativeProductTestSwap S S Ψ := by
  ext z
  rfl

theorem firstMetricNegativeTest_eq_source {n : ℕ} (hn : 0<n)
    (S : Opens (Space n)) (g : MatrixField n)
    (hg : SmoothPositiveMatrix (S : Set (Space n)) g) (Ψ : ProductTest S) :
    firstMetricNegativeTest S g Ψ =
      nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ := by
  classical
  have hex : ∃ φ : ProductTest S,∀ z : Space n×Space n,
      φ z = -coordinateMetricLaplace g (fun x => Ψ (x,z.2)) z.1 := by
    refine ⟨nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ,?_⟩
    intro z
    exact nativeFirstVariableMetricNegativeTestCLM_apply hn S S g hg Ψ z.1 z.2
  unfold firstMetricNegativeTest
  rw [dif_pos hex]
  ext z
  exact (Classical.choose_spec hex z).trans
    (nativeFirstVariableMetricNegativeTestCLM_apply hn S S g hg Ψ z.1 z.2).symm

theorem secondJetLaplace_eq_source {n : ℕ} (g : MatrixField n) (x : Space n) :
    secondJetLaplace g x = CalderonPatch.laplaceOnSecondJet g x := rfl

theorem scalarSecondJet_eq_source {n : ℕ} [NeZero n]
    (U : Set (Space n)) (hU : IsOpen U) (u : Space n→ℝ)
    (hu : ContDiffOn ℝ ∞ u U) (x : Space n) (hx : x∈U) :
    scalarSecondJet u x = CalderonPatch.smoothSecondJet hU hx u hu := by
  classical
  have hs : (coordinateHessian u x).transpose=coordinateHessian u x :=
    CalderonN.hessian_transpose hU hu hx
  unfold scalarSecondJet
  rw [dif_pos hs]
  rfl

theorem greenPoleSecondJet_eq_source {m : ℕ}
    (S : Opens (Space (m+1))) (G : Space (m+1)×Space (m+1)→ℝ)
    (hG : ContDiffOn ℝ ∞ G (offDiagonal (S : Set (Space (m+1)))))
    {U : Set (Space (m+1))} (hUS : U⊆(S : Set (Space (m+1))))
    (P : Space (m+1)) (hPS : P∈(S : Set (Space (m+1))))
    (hPU : P∉U) :
    greenPoleSecondJet G P =
      localGreenPoleSecondJet S G hG hUS P hPS hPU := by
  funext z
  have hc : ContDiffOn ℝ ∞ (fun x : Space (m+1) => G (x,(z : Space (m+1))))
      ((S : Set (Space (m+1))) \ {(z : Space (m+1))}) :=
    hG.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx =>
      ⟨hx.1,hUS z.property,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)
  exact scalarSecondJet_eq_source _ (S.isOpen.sdiff isClosed_singleton) _ hc P
    ⟨hPS,fun he => hPU ((mem_singleton_iff.mp he) ▸ z.property)⟩

theorem graphHorizontalProjection_eq_source (m : ℕ) (x : Space (m+1)) :
    graphHorizontalProjection m x =
      WeightedCalderon.GreenSource.graphHorizontalProjection m x := rfl

theorem greenFiniteCombination_eq_source {m k : ℕ}
    (u : Fin k→Space (m+1)→ℝ) (c : Fin k→ℝ) :
    greenFiniteCombination u c = WeightedCalderon.GreenSource.finiteScalarFamily u c := rfl

end PalomarPaper
end
