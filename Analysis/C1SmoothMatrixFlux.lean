module
public import NativeH1MatrixEnergy
public import ClassicalNoncriticalEquation
public import PDE.Analysis.Calculus.Gradient.HessianBounds

/-! Actual finite-order classical conductivity flux and genuine native
energy pairings. A constructed C2 representative supplies a true global
C1 flux. Actual weak-coordinate uniqueness identifies the native matrix
energy with its literal classical flux integral; continuous compact-test
equations recover actual pointwise zero divergence. No smooth kernel,
classical PDE or boundary regularity certificate is introduced.
New proof assembly: Codex AI. Attributed real
native matrix integral, weak uniqueness, finite gradient calculus and
compact-test fundamental lemma reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

 def classicalSmoothMatrixFlux (G : CalderonN.MetricField n) (g : Space n → ℝ) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => ∑ j : Fin n,G x i j*PDE.partialDeriv j g x)

 theorem classicalSmoothMatrixFlux_contDiff_one
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (g : Space n → ℝ) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (classicalSmoothMatrixFlux G g) := by
  have hgrad := PDE.Analysis.contDiff_gradient_of_contDiff_two hg
  apply contDiffOn_univ.mp
  apply contDiffOn_piLp' 2
  intro i
  change ContDiffOn ℝ 1 (fun x => ∑ j : Fin n,G x i j*PDE.partialDeriv j g x) univ
  apply ContDiffOn.sum
  intro j hj
  have hd : ContDiffOn ℝ 1 (PDE.partialDeriv j g) univ := by
    have h : ContDiffOn ℝ 1 (fun x => gradient g x j) univ := ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad).contDiffOn
    simpa only [PDE.gradient_apply_eq_partialDeriv] using h
  exact ((hG.1 i j).of_le (by simp)).mul hd

 theorem classicalSmoothMatrixFlux_pairing_symmetric
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (g h : Space n → ℝ) (x : Space n) :
    ⟪classicalSmoothMatrixFlux G g x,gradient h x⟫_ℝ=
      ⟪classicalSmoothMatrixFlux G h x,gradient g x⟫_ℝ := by
  have hsym (i j : Fin n) : G x i j=G x j i := by
    have hs := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hG.2 x (mem_univ x)).1
    simpa only [Matrix.conjTranspose_apply,star_trivial] using hs.symm
  rw [EuclideanSpace.real_inner_eq_sum,EuclideanSpace.real_inner_eq_sum]
  change (∑ i : Fin n,(∑ j : Fin n,G x i j*PDE.partialDeriv j g x)*(gradient h x) i)=
    ∑ i : Fin n,(∑ j : Fin n,G x i j*PDE.partialDeriv j h x)*(gradient g x) i
  simp only [Finset.sum_mul,PDE.gradient_apply_eq_partialDeriv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsym j i]
  ring

 theorem nativeH1MatrixEnergy_classical_representatives {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (G : CalderonN.MetricField (m+1))
    (hG : CalderonN.SmoothMetric univ G)
    (U V : H¹((D.carrier : Set (Space (m+1)))))
    (g h : Space (m+1) → ℝ) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hU : (wkpBaseCoordinateCLM U : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] g)
    (hV : (wkpBaseCoordinateCLM V : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] h) :
    Integrable (fun x => ⟪classicalSmoothMatrixFlux G g x,gradient h x⟫_ℝ) (domainMeasure D.carrier) ∧
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) U V=
        ∫ x,⟪classicalSmoothMatrixFlux G g x,gradient h x⟫_ℝ ∂domainMeasure D.carrier := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  have hAA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i j : Fin (m+1),A i j x=G x i j :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => globalSmoothTensorGraph_base_ae D G hG 1 i j))
  have hUg : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ j : Fin (m+1),wkpCoordinateCLM (singleDerivIndex (m+1) j) U x=PDE.partialDeriv j g x :=
    ae_all_iff.mpr (fun j => wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn D.carrier.isOpen U hg.contDiffOn hU j)
  have hVh : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i : Fin (m+1),wkpCoordinateCLM (singleDerivIndex (m+1) i) V x=PDE.partialDeriv i h x :=
    ae_all_iff.mpr (fun i => wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn D.carrier.isOpen V hh.contDiffOn hV i)
  have hpt : (fun x => ∑ i : Fin (m+1),∑ j : Fin (m+1),
      A i j x*wkpCoordinateCLM (singleDerivIndex (m+1) j) U x*
        wkpCoordinateCLM (singleDerivIndex (m+1) i) V x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪classicalSmoothMatrixFlux G g x,gradient h x⟫_ℝ := by
    filter_upwards [hAA,hUg,hVh] with x hAx hUx hVx
    rw [EuclideanSpace.real_inner_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (∑ j : Fin (m+1),A i j x*wkpCoordinateCLM (singleDerivIndex (m+1) j) U x*
      wkpCoordinateCLM (singleDerivIndex (m+1) i) V x)=
        (∑ j : Fin (m+1),G x i j*PDE.partialDeriv j g x)*(gradient h x) i
    rw [Finset.sum_mul,PDE.gradient_apply_eq_partialDeriv]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hAx i j,hUx j,hVx i]
  have hm := native_matrix_bilinear_integral A
    (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
    (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)
  exact ⟨hm.1.congr hpt,hm.2.trans (integral_congr_ae hpt)⟩

 theorem classical_C1_divergence_eq_zero_of_inner_tests
    (U : Set (Space n)) (hU : IsOpen U) (Q : Space n → Space n) (hQ : ContDiff ℝ 1 Q)
    (htest : ∀ φ : TestFunctionOn n U,
      (∫ x,⟪Q x,gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n U)=0) :
    ∀ x ∈ U,PDE.divergence Q x=0 := by
  let O : Opens (Space n) := ⟨U,hU⟩
  have hw := Nonlinear.hasZeroWeakDivergenceOn_of_continuousOn_inner_tests O Q hQ.continuous.continuousOn (by
    intro φ
    let ψ : TestFunctionOn n U := ⟨⟨(φ : Space n → ℝ),φ.contDiff,φ.hasCompactSupport,subset_univ _⟩,φ.tsupport_subset⟩
    have heq : (∫ x in U,⟪Q x,gradient (φ : Space n → ℝ) x⟫_ℝ)=
        ∫ x,⟪Q x,gradient (φ : Space n → ℝ) x⟫_ℝ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : gradient (φ : Space n → ℝ) x=0 := by
        rw [gradient,fderiv_of_notMem_tsupport ℝ (fun hs => hx (φ.tsupport_subset hs)),map_zero]
      rw [hz,inner_zero_right]
    exact heq.symm.trans (htest ψ))
  exact Nonlinear.classical_component_divergence_eq_zero_of_weak U hU (fun i x => Q x i)
    (fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hQ).contDiffOn) hw

end WeightedCalderon.GreenSource
