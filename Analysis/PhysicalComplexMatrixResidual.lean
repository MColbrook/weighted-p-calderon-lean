module
public import ParametricMatrixBoundaryForcing
public import PhysicalComplexTrialComponents

/-! Literal complex negative-divergence forcing and its actual physical matrix
test identity. Real and imaginary parts use the genuine real operator. Joint
smoothness and common support are proved, not supplied as analytic certificates.
Codex AI; attributed pinned joint operator calculus
and actual matrix-load identities are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonN.Elliptic
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def complexMatrixResidual (G : MetricField n) (τ : P × Space n → ℂ)
    (q : P × Space n) : ℂ :=
  ⟨-(Lop (fun i j x => G x i j) (fun x => (τ (q.1,x)).re) q.2),
    -(Lop (fun i j x => G x i j) (fun x => (τ (q.1,x)).im) q.2)⟩

theorem complexMatrixResidual_joint_contDiff
    (G : MetricField n) (hG : SmoothMetric univ G)
    (τ : P × Space n → ℂ) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (complexMatrixResidual G τ) := by
  have ha : ∀ i j, CalderonN.Elliptic.Strict.JointSmooth
      (fun _ : P => fun x => G x i j) :=
    fun i j => (contDiffOn_univ.mp (hG.1 i j)).comp contDiff_snd
  have hr := (CalderonN.Elliptic.Strict.jointSmooth_Lop
    (f := fun t x => (τ (t,x)).re) ha (Complex.reCLM.contDiff.comp hτ)).neg
  have hi := (CalderonN.Elliptic.Strict.jointSmooth_Lop
    (f := fun t x => (τ (t,x)).im) ha (Complex.imCLM.contDiff.comp hτ)).neg
  convert (Complex.ofRealCLM.contDiff.comp hr).add
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : P × Space n => Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp hi)) using 1
  funext q
  apply Complex.ext <;> simp [complexMatrixResidual]

theorem complexMatrixResidual_common_support
    (G : MetricField n) (τ : P × Space n → ℂ)
    {K : Set (Space n)} (hK : IsClosed K)
    (hSupp : ∀ p x,x∉K → τ (p,x)=0) :
    ∀ p x,x∉K → complexMatrixResidual G τ (p,x)=0 := by
  intro p x hx
  have hS (L : ℂ →L[ℝ] ℝ) : tsupport (fun y => L (τ (p,y)))⊆K := by
    apply closure_minimal ?_ hK
    intro y hy
    by_contra h
    apply hy
    change L (τ (p,y))=0
    rw [hSupp p y h,map_zero]
  have hr := CalderonN.Elliptic.CutoffCommutator.Lop_eq_zero_of_not_mem_tsupport
    (fun i j y => G y i j) (chi := fun y => (τ (p,y)).re)
    (fun h => hx (hS Complex.reCLM h))
  have hi := CalderonN.Elliptic.CutoffCommutator.Lop_eq_zero_of_not_mem_tsupport
    (fun i j y => G y i j) (chi := fun y => (τ (p,y)).im)
    (fun h => hx (hS Complex.imCLM h))
  apply Complex.ext <;> simp [complexMatrixResidual,hr,hi]

theorem complexMatrixResidual_eq_actual_test_forcing
    (G : MetricField n) (hG : SmoothMetric univ G)
    (τ : P × Space n → ℂ) (p : P)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Space n)),ℂ))
    (hφ : φ.toFun=fun x => τ (p,x)) (x : Space n) :
    complexMatrixResidual G τ (p,x)=
      (⟨matrixBoundaryForcing G hG (physicalComplexTrialComponent φ Complex.reCLM) x,
        matrixBoundaryForcing G hG (physicalComplexTrialComponent φ Complex.imCLM) x⟩ : ℂ) := by
  rw [matrixBoundaryForcing_eq_negativeLop,matrixBoundaryForcing_eq_negativeLop]
  simp only [complexMatrixResidual,physicalComplexTrialComponent,hφ,Function.comp_def]
  rfl

end WeightedCalderon.DistributionRegularity
