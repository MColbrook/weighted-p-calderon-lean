module
public import MatrixSameCutoffSymmetry
public import UniformTestForcing

/-! True smooth-SPD negative-divergence loads of ambient compact smooth
boundary lifts. The lift may cross the physical boundary. Actual compact
flux derivatives construct a genuine global test forcing, and real ambient
integration by parts gives its physical-domain compact-test equation.
No zero trace of the boundary lift, source cancellation or operator/DN
identity is assumed. This supplies actual loads for the later variational
cutoff inverse comparison. New assembly: Codex AI;
attributed compact-test calculus and real coefficient foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {n : ℕ}

 def matrixBoundaryFluxTest
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (i : Fin n) : 𝓓((⊤ : Opens (Space n)),ℝ) :=
  ∑ j : Fin n,⟨fun x => G x i j*derivative (EuclideanSpace.single j (1 : ℝ)) φ x,
    (contDiffOn_univ.mp (hG.1 i j)).mul (derivative (EuclideanSpace.single j (1 : ℝ)) φ).contDiff,
    (derivative (EuclideanSpace.single j (1 : ℝ)) φ).hasCompactSupport.mul_left,subset_univ _⟩

 theorem matrixBoundaryFluxTest_apply
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (i : Fin n) (x : Space n) :
    matrixBoundaryFluxTest G hG φ i x =
      ∑ j : Fin n,G x i j*PDE.partialDeriv j φ.toFun x := by
  simp only [matrixBoundaryFluxTest,FunLike.coe_sum,Finset.sum_apply,derivative_apply,PDE.partialDeriv]
  rfl

 theorem matrixBoundaryFluxTest_tsupport_subset
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (i : Fin n) :
    tsupport (matrixBoundaryFluxTest G hG φ i : Space n → ℝ) ⊆ tsupport φ.toFun := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hout
  apply hx
  rw [matrixBoundaryFluxTest_apply]
  have hd : fderiv ℝ φ.toFun x=0 := fderiv_of_notMem_tsupport ℝ hout
  simp only [PDE.partialDeriv,hd,zero_apply,mul_zero,Finset.sum_const_zero]

 def matrixBoundaryForcing
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) : 𝓓((⊤ : Opens (Space n)),ℝ) :=
  -∑ i : Fin n,derivative (EuclideanSpace.single i (1 : ℝ)) (matrixBoundaryFluxTest G hG φ i)

 theorem matrixBoundaryForcing_apply
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (x : Space n) :
    matrixBoundaryForcing G hG φ x =
      -∑ i : Fin n,PDE.partialDeriv i
        (fun y => ∑ j : Fin n,G y i j*PDE.partialDeriv j φ.toFun y) x := by
  simp only [matrixBoundaryForcing,FunLike.coe_neg,Pi.neg_apply,FunLike.coe_sum,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [derivative_apply]
  exact congrArg (fun f : Space n → ℝ => (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)))
    (funext fun y => matrixBoundaryFluxTest_apply G hG φ i y)

 theorem matrixBoundaryForcing_tsupport_subset
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) :
    tsupport (matrixBoundaryForcing G hG φ : Space n → ℝ) ⊆ tsupport φ.toFun := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hout
  apply hx
  have hd (i : Fin n) : fderiv ℝ (matrixBoundaryFluxTest G hG φ i : Space n → ℝ) x=0 :=
    fderiv_of_notMem_tsupport ℝ
      (fun h => hout (matrixBoundaryFluxTest_tsupport_subset G hG φ i h))
  simp only [matrixBoundaryForcing,FunLike.coe_neg,Pi.neg_apply,FunLike.coe_sum,
    Finset.sum_apply,derivative_apply,hd,zero_apply,Finset.sum_const_zero,neg_zero]

 def matrixBoundaryForcingLp (Ω : Set (Space n))
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) : DerivLp n 2 Ω :=
  let F := matrixBoundaryForcing G hG φ
  let hF : MemLp (F : Space n → ℝ) 2 (SobolevSpace.domainMeasure n Ω) :=
    F.contDiff.continuous.memLp_of_hasCompactSupport F.hasCompactSupport
  hF.toLp (F : Space n → ℝ)

 theorem matrixBoundaryForcingLp_ae (Ω : Set (Space n))
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) :
    (matrixBoundaryForcingLp Ω G hG φ : Space n → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] (matrixBoundaryForcing G hG φ : Space n → ℝ) :=
  ((matrixBoundaryForcing G hG φ).contDiff.continuous.memLp_of_hasCompactSupport
    (matrixBoundaryForcing G hG φ).hasCompactSupport).coeFn_toLp

 theorem matrixBoundaryForcing_pairing_ambient
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ ψ : 𝓓((⊤ : Opens (Space n)),ℝ)) :
    (∫ x : Space n,matrixBoundaryForcing G hG φ x*ψ x) =
      ∫ x : Space n,∑ i : Fin n,matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.toFun x := by
  let Fi := matrixBoundaryFluxTest G hG φ
  have hpair (i : Fin n) :
      pairing (derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψ =
        -pairing (Fi i) (derivative (EuclideanSpace.single i (1 : ℝ)) ψ) := by
    have hi := pairing_derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i) ψ
    linarith
  calc
    _ = -(∑ i : Fin n,pairing (derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψ) := by
      change pairing (-∑ i : Fin n,derivative (EuclideanSpace.single i (1 : ℝ)) (Fi i)) ψ = _
      rw [pairing_neg_left,pairing_sum_left]
    _ = ∑ i : Fin n,pairing (Fi i) (derivative (EuclideanSpace.single i (1 : ℝ)) ψ) := by
      simp_rw [hpair]
      rw [Finset.sum_neg_distrib,neg_neg]
    _ = ∫ x : Space n,∑ i : Fin n,Fi i x*derivative (EuclideanSpace.single i (1 : ℝ)) ψ x :=
      (integral_finsetSum _ (fun i _ => pairing_integrable (Fi i)
        (derivative (EuclideanSpace.single i (1 : ℝ)) ψ))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      apply Finset.sum_congr rfl
      intro i hi
      rw [derivative_apply]
      rfl

 theorem matrixBoundaryForcing_tested
    (Ω : Set (Space n)) (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space n)),ℝ)) (ψ : TestFunctionOn n Ω) :
    (∫ x,∑ i : Fin n,matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.1.toFun x
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x,matrixBoundaryForcingLp Ω G hG φ x*ψ.1.toFun x
        ∂SobolevSpace.domainMeasure n Ω := by
  have hl : (∫ x,∑ i : Fin n,matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.1.toFun x
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x : Space n,∑ i : Fin n,matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.1.toFun x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd : fderiv ℝ ψ.1.toFun x=0 :=
      fderiv_of_notMem_tsupport ℝ (fun hs => hx (ψ.2 hs))
    simp only [PDE.partialDeriv,hd,zero_apply,mul_zero,Finset.sum_const_zero]
  have hr : (∫ x,matrixBoundaryForcing G hG φ x*ψ.1.toFun x
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x : Space n,matrixBoundaryForcing G hG φ x*ψ.1.toFun x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (ψ.2 hs)),mul_zero]
  calc
    _ = ∫ x : Space n,∑ i : Fin n,matrixBoundaryFluxTest G hG φ i x*PDE.partialDeriv i ψ.1.toFun x := hl
    _ = ∫ x : Space n,matrixBoundaryForcing G hG φ x*ψ.1.toFun x :=
      (matrixBoundaryForcing_pairing_ambient G hG φ ψ.1).symm
    _ = ∫ x,matrixBoundaryForcing G hG φ x*ψ.1.toFun x ∂SobolevSpace.domainMeasure n Ω := hr.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [matrixBoundaryForcingLp_ae Ω G hG φ] with x hx
      rw [hx]

end WeightedCalderon.GreenSource
