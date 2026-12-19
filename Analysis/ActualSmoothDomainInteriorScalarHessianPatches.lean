module
public import ActualSmoothDomainScalarH2State
public import ActualH1ScalarCommutatorFromH2
public import ActualCompactScalarCommutatorHolder
public import ActualSmoothMatrixFirstCoordinateHolder
public import ActualNativeScalarCommutatorReading
public import ActualNativeClassicalFiniteJets
public import ActualSmoothDomainPrescribedGradientInteriorPatch
public import ActualNativeLocalH2GradientClassical
public import ActualFiniteTangentialScalarFamily
import Mathlib.Tactic
/-! Interior SAME-exponent Hessian readings from the ORIGINAL scalar H10 law.
A genuine global H2 graph is constructed, every coordinate derivative is a
true H1 state (no false zero-trace claim), and its exact undifferentiated
commutator forcing is derived. The sharp H1 interior theorem supplies every
Hessian row. Actual native uniqueness identifies derivatives of the SAME
original closed-gradient reading. No H2/Hessian/Df/derivative-PDE certificate.
Codex AI; pinned principal H2, native product/distribution, Root scalar
commutator and Physical prescribed-exponent interior proofs are attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_domain_interior_scalar_hessian_patches
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    {q : ℝ≥0∞} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => g x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (f0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1)→ℝ)
    (hf0 : (f0 : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    {Cf CG γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hfH : HolderOnWith Cf γ f (closure (D.carrier : Set (Space (m+1)))))
    (G : Fin (m+1)→Space (m+1)→ℝ)
    (hGC : ∀ i,ContinuousOn (G i) (closure (D.carrier : Set (Space (m+1)))))
    (hGH : ∀ i,HolderOnWith CG γ (G i) (closure (D.carrier : Set (Space (m+1)))))
    (hGRead : ∀ i,G i
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        derivCoordCLM i U)
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=⟪f0,baseCoordCLM V⟫_ℝ) :
    ∀ P∈(D.carrier : Set (Space (m+1))),
      ∃ (r : ℝ) (C : ℝ≥0) (H : Fin (m+1)→Fin (m+1)→Space (m+1)→ℝ),
        0<r ∧ closedBall P (2*r)⊆(D.carrier : Set (Space (m+1))) ∧
        (∀ i j,HolderOnWith C γ (H i j) (closedBall P r)) ∧
        ∀ i,ContDiffOn ℝ 1 (G i) (ball P r) ∧
          ∀ x∈ball P r,HasFDerivAt (G i)
            (∑ j,H i j x • (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ)) x := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨A,W,hAB,hLow,hWPDE⟩ :=
    exists_actual_smooth_domain_scalar_H2_state D g hg B hB U f0 hWeak
  have hARead (i j : Fin (m+1)) :
      (wkpBaseCoordinateCLM (A i j) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => g x i j := by rw [hAB i j];exact hB i j
  have hDRead (k i j : Fin (m+1)) :
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          PDE.partialDeriv k (fun x => g x i j) := by
    have hh := actual_native_classical_finite_jet_reading_on_open_room
      D.carrier.isOpen (Subset.rfl : (D.carrier : Set (Space (m+1)))⊆_)
      (A i j) (fun x => g x i j)
      ((contDiffOn_univ.mp (hg.1 i j)).of_le (by simp))
      (by filter_upwards [hARead i j] with x hx _;exact hx)
      (singleDerivIndex (m+1) k)
    simpa [PDE.iteratedPartialDeriv] using! hh
  have hGrad (j : Fin (m+1)) :
      (wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (lowerOrderCLM (by omega : 1≤2) W) : Space (m+1)→ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] G j := by
    rw [hLow]
    exact (hGRead j).symm
  obtain ⟨hDC,Cd,hDH⟩ := exists_actual_smooth_matrix_first_coordinate_holder D g hg γ hγ1.le
  obtain ⟨α,Λ,Ka,hα,hΛ,hCoeff,hCap,hEll⟩ :=
    exists_actual_smooth_domain_coefficient_holder_budgets D g hg γ hγ1.le
  have hTangent (k : Fin (m+1)) := exists_actual_H1_scalar_commutator_from_H2
    D.carrier.isOpen A W f0 hWPDE k
  choose T F hT hFFormula hTPDE using hTangent
  let Fr (k i : Fin (m+1)) (x : Space (m+1)) :=
    -(∑ j,PDE.partialDeriv k (fun y => g y i j) x*G j x)-(if i=k then f x else 0)
  have hForceH (k : Fin (m+1)) : ∃ C : ℝ≥0,∀ i,HolderOnWith C γ (Fr k i)
      (closure (D.carrier : Set (Space (m+1)))) :=
    exists_actual_compact_scalar_commutator_holder
      (closure (D.carrier : Set (Space (m+1)))) D.bounded.isCompact_closure
      (fun i j => PDE.partialDeriv k (fun y => g y i j)) G f
      hγ0 (hDH k) hGH hfH k
  choose CF hForceHolder using hForceH
  have hForceRead (k i : Fin (m+1)) : (F k i : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] Fr k i := by
    rw [hFFormula k i]
    have hh := actual_native_scalar_commutator_reading univ
      (fun i j => wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j))
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j)
        (lowerOrderCLM (by omega : 1≤2) W))
      f0 (fun i j => PDE.partialDeriv k (fun y => g y i j)) G f
      (fun i j => (hDRead k i j).mono (fun x hx _ => hx))
      (fun j => (hGrad j).mono (fun x hx _ => hx))
      (hf0.mono (fun x hx _ => hx)) k i
    filter_upwards [hh] with x hx
    exact hx (mem_univ x)
  intro P hP
  have hOne (k : Fin (m+1)) :=
    exists_actual_interior_patch_prescribed_gradient hq2 hq hα hΛ hγ0 hγ1
      D.carrier.isOpen (fun i j => wkpBaseCoordinateCLM (A i j))
      (fun i j x => g x i j) hCoeff hARead hCap hEll
      (T k) (F k) (Fr k)
      (fun i => (hForceHolder k i).mono subset_closure)
      (hForceRead k) (hTPDE k) P hP
  choose rad cost H hRad hSub hHC hHH hHAE using hOne
  let budget : Fin (m+1)→ℝ≥0 := fun k => Real.toNNReal (rad k)
  have hBudget (k : Fin (m+1)) : 0<budget k := Real.toNNReal_pos.mpr (hRad k)
  obtain ⟨ρ,hρ,_hρ1,hρB⟩ :=
    exists_actual_positive_finite_common_holder_exponent budget hBudget
  let r : ℝ := ρ
  have hr : 0<r := hρ
  have hrRad (k : Fin (m+1)) : r≤rad k := by
    have hb : (ρ : ℝ)≤(budget k : ℝ) := by exact_mod_cast hρB k
    simpa only [budget,Real.coe_toNNReal _ (hRad k).le] using hb
  have hBallSub : ball P r⊆(D.carrier : Set (Space (m+1))) :=
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hrRad (0 : Fin (m+1))]))).trans
        (hSub 0)
  have hClosedSub : closure (ball P r)⊆closure (D.carrier : Set (Space (m+1))) :=
    closure_mono hBallSub
  have hHRead (i j : Fin (m+1)) : H i j
      =ᵐ[SobolevSpace.domainMeasure (m+1) (ball P r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (h2FirstDerivativeFamily W i) := by
    have hh := (hHAE i j).filter_mono
      (ae_mono (domainMeasure_le (ball_subset_ball (hrRad i))))
    rw [hT i] at hh
    exact hh
  have hGLocal (i : Fin (m+1)) : G i
      =ᵐ[SobolevSpace.domainMeasure (m+1) (ball P r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (lowerOrderCLM (by omega : 1≤2) W) :=
    (hGrad i).symm.filter_mono (ae_mono (domainMeasure_le hBallSub))
  have hHLocalCont (i j : Fin (m+1)) :
      ContinuousOn (H i j) (closure (ball P r)) := by
    apply (hHC i j).mono
    rw [closure_ball P hr.ne']
    exact closedBall_subset_closedBall (hrRad i)
  have hClass := actual_native_local_H2_gradient_classical
    isOpen_ball hBallSub W G H
    (fun i => (hGC i).mono hClosedSub) hHLocalCont hGLocal hHRead
  refine ⟨r,∑ i,cost i,H,hr,?_,?_,hClass⟩
  · exact (closedBall_subset_closedBall (by linarith [hrRad (0 : Fin (m+1))])).trans (hSub 0)
  · intro i j
    exact ((hHH i j).mono (closedBall_subset_closedBall (hrRad i))).mono_const
      (Finset.single_le_sum (fun i _ => show (0 : ℝ≥0)≤cost i from zero_le)
        (Finset.mem_univ i))
end WeightedCalderon.CriticalRegularity
