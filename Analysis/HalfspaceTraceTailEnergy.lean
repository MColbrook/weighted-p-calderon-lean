module
public import HalfspaceUpperTailState
public import HalfspaceTraceTailTesting
public import AtlasFreeCutoffEnergy

/-! True boundary upper-tail energy for arbitrary H1 states with trace bound.
The state itself is not assumed H10. The actual trace-order theorem builds
the genuine squared-cutoff H10 hard-tail test. Exact weak indicator rows
identify the literal coefficient form with the tail form. Testing the true
all-H10 one-coordinate divergence-load equation gives the quantitative
energy bound with the UNDifferentiated actual L2 load. No normal trace
certificate, derivative infinity bound, gradient C0 or energy premise.
Reuse: attributed actual native cutoff/tail/ACL proofs and root positive
matrix algebra in the separately checked atlas-free energy assembly.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem halfspace_trace_upperTail_cutoff_mem_H10 {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  obtain ⟨v,hv,_⟩ := exists_halfspace_H10_squaredCutoff_tail η k U htrace
  have he : cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U)=v.val := by
    apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper (m+1))
    filter_upwards [cutoffCLM_base_apply_ae (squaredCutoff η) (halfspaceUpperTailState k hk U),
      halfspaceUpperTailState_base_ae k hk U,hv] with x hc ht hb
    change wkpBaseCoordinateCLM (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U)) x=
      wkpBaseCoordinateCLM v.val x
    change wkpBaseCoordinateCLM (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U)) x=
      (squaredCutoff η).toFun x*wkpBaseCoordinateCLM (halfspaceUpperTailState k hk U) x at hc
    rw [hc,ht,hb]
    change η.toFun x*η.toFun x*max (wkpBaseCoordinateCLM U x-k) 0=
      η.toFun x^2*max (wkpBaseCoordinateCLM U x-k) 0
    ring
  rw [he]
  exact v.property

 def halfspaceTraceUpperCutoffTest {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (k : ℝ) (hk : 0 ≤ k) (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k) :
    H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
  ⟨cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U),
    halfspace_trace_upperTail_cutoff_mem_H10 U k hk htrace η⟩

 theorem halfspace_trace_upper_cutoff_form_eq {m : ℕ}
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator B) U
      (halfspaceTraceUpperCutoffTest η k hk U htrace)=
    interiorVariableCoeffForm (multiplicationCoefficientOperator B) (halfspaceUpperTailState k hk U)
      (halfspaceTraceUpperCutoffTest η k hk U htrace) := by
  classical
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  simp only [interiorVariableCoeffForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have hvd : (derivCoordCLM i v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x =>
        (squaredCutoff η).toFun x*wkpCoordinateCLM (singleDerivIndex (m+1) i) T x+
          PDE.iteratedPartialDeriv [i] (squaredCutoff η).toFun x*wkpBaseCoordinateCLM T x := by
    change (wkpCoordinateCLM (singleDerivIndex (m+1) i) v.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    rw [show v.val=cutoffCLM (squaredCutoff η) T from rfl]
    exact cutoffCLM_singleDeriv_apply_ae (squaredCutoff η) T i
  filter_upwards [multiplicationCoefficientOperator_apply_ae B i j
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) U),
    multiplicationCoefficientOperator_apply_ae B i j (wkpCoordinateCLM (singleDerivIndex (m+1) j) T),
    halfspaceUpperTailState_derivative_ae k hk U i,
    halfspaceUpperTailState_derivative_ae k hk U j,
    halfspaceUpperTailState_base_ae k hk U,hvd] with x hleft hright hi hj hbase htest
  change wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=
    (if k < wkpBaseCoordinateCLM U x then wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0) at hi
  change wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
    (if k < wkpBaseCoordinateCLM U x then wkpCoordinateCLM (singleDerivIndex (m+1) j) U x else 0) at hj
  change wkpBaseCoordinateCLM T x=max (wkpBaseCoordinateCLM U x-k) 0 at hbase
  change inner ℝ _ ((derivCoordCLM i v) x)=inner ℝ _ ((derivCoordCLM i v) x)
  by_cases hx : k < wkpBaseCoordinateCLM U x
  · simp only [ite_eq_left hx] at hj
    rw [hleft,hright,hj]
  · simp only [ite_eq_right hx] at hi hj
    have ht0 : wkpBaseCoordinateCLM T x=0 :=
      hbase.trans (max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)))
    simp only [hi,ht0,mul_zero,add_zero] at htest
    simp only [htest,inner_zero_right]

 theorem halfspace_trace_upper_divergence_energy {m : ℕ}
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    {α : ℝ} (hB : AEUniformlyElliptic B α) (hSym : AESymmetricCoefficient B)
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (j : Fin (m+1))
    (hEq : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      interiorVariableCoeffForm (multiplicationCoefficientOperator B) U v = -⟪F,derivCoordCLM j v⟫)
    (k : ℝ) (hk : 0 ≤ k)
    (htrace : ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ k)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    let T := halfspaceUpperTailState k hk U
    let c : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let X := fun i : Fin (m+1) => c • wkpCoordinateCLM (singleDerivIndex (m+1) i) T
    let Y := fun i : Fin (m+1) => partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η i • wkpBaseCoordinateCLM T
    α^2*∑ i,‖X i‖^2 ≤ 8*α*WeightedCalderon.CriticalRegularity.nativeMatrixBilinear B Y Y+
      12*‖c • F‖^2+2*α^2*‖Y j‖^2 := by
  let T := halfspaceUpperTailState k hk U
  let v := halfspaceTraceUpperCutoffTest η k hk U htrace
  have heq : interiorVariableCoeffForm (multiplicationCoefficientOperator B) T v = -⟪F,derivCoordCLM j v⟫ :=
    (halfspace_trace_upper_cutoff_form_eq B U k hk htrace η).symm.trans (hEq v)
  exact atlasFree_cutoff_divergence_energy B hB hSym F T j η v rfl heq

end WeightedCalderon.Extension
