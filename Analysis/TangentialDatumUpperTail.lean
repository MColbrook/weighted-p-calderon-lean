module

public import TangentialDatumLowerTail
public import NativeNormalCutoffBalance
public import HalfspaceUpperTailState

/-! Actual tangential upper-tail tests from the genuine smooth datum.
The trace of the true H2 tangential component is identified by the
accepted cutoff trace decomposition. A datum upper bound on only the
nonzero face window constructs the actual squared-cutoff H10 test.
Its graph equals the genuine native cutoff of the upper tail; every
weak row follows from Leibniz, without a supplied test certificate,
unknown gradient continuity, global trace order or reflected equation.
Reuse: TangentialDatumLowerTail trace proof by Codex AI;
HalfspaceLocalLowerTailTesting actual arbitrary-level window tail construction
and pinned PDEAtlas native graph uniqueness/cutoff calculus.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.Extension
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_tangential_datum_upper_tail_H10 {m : ℕ}
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (i : Fin (m+1)) (hi : i ≠ PDE.Common.lastIndex (n := m+1))
    (η θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (k : ℝ)
    (hθ : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      θ.toFun (joinTangentialNormal (y,0))=1)
    (hdatum : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      PDE.partialDeriv i f (joinTangentialNormal (y,0)) ≤ k) :
    ∃ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (wkpBaseCoordinateCLM v.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          (fun x => η.toFun x^2*
            max (wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x-k) 0) ∧
      ∀ l : Fin (m+1),
        (wkpCoordinateCLM (singleDerivIndex (m+1) l) v.val :
          EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
            fun x => if k < wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x then
              η.toFun x^2*wkpCoordinateCLM (singleDerivIndex (m+1) l)
                (partialDerivCLM i (W+H)) x+
                2*η.toFun x*PDE.iteratedPartialDeriv [l] η.toFun x*
                  (wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x-k)
              else 0 := by
  apply exists_halfspace_H10_squaredCutoff_tail_on_face_window
  filter_upwards [native_halfspace_tangential_datum_cutoff_trace_ae W H hW f hf hH i hi θ,
    halfspace_Hilbert_trace_cutoff_ae θ (partialDerivCLM i (W+H))] with y hd hc
  intro hηy
  rw [hθ y hηy,one_mul] at hd hc
  exact (hd.symm.trans hc).symm.trans_le (hdatum y hηy)

theorem exists_actual_tangential_datum_upper_cutoff_test {m : ℕ}
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (i : Fin (m+1)) (hi : i ≠ PDE.Common.lastIndex (n := m+1))
    (η θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (k : ℝ) (hk : 0 ≤ k)
    (hθ : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      θ.toFun (joinTangentialNormal (y,0))=1)
    (hdatum : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      PDE.partialDeriv i f (joinTangentialNormal (y,0)) ≤ k) :
    let T := halfspaceUpperTailState k hk (partialDerivCLM i (W+H));
    ∃ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      v.val=cutoffCLM (squaredCutoff η) T ∧
      ∀ j,derivCoordCLM j v=
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η) •
          wkpCoordinateCLM (singleDerivIndex (m+1) j) T+
        (2 : ℝ) • (testFunctionLpTop (Ω := HalfSpace.upper (m+1))
          (nativeCutoffDerivativeProduct η j) • wkpBaseCoordinateCLM T) := by
  intro T
  obtain ⟨v,hvb,_hvd⟩ := exists_actual_tangential_datum_upper_tail_H10
    W H hW f hf hH i hi η θ k hθ hdatum
  have heq : v.val=cutoffCLM (squaredCutoff η) T := by
    apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
    rw [native_H1_cutoff_base_eq]
    apply Lp.ext
    filter_upwards [hvb,halfspaceUpperTailState_base_ae k hk (partialDerivCLM i (W+H)),
      testFunctionLpTop_apply_ae (Ω := HalfSpace.upper (m+1)) (squaredCutoff η),
      Lp.coeFn_lpSMul (r := (2 : ENNReal))
        (testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (squaredCutoff η))
        (wkpBaseCoordinateCLM T)] with x hv ht hq hm
    rw [hv,hm]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    rw [hq]
    change η.toFun x^2*max (wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x-k) 0=
      (η.toFun x*η.toFun x)*wkpBaseCoordinateCLM T x
    change wkpBaseCoordinateCLM T x=
      max (wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x-k) 0 at ht
    rw [ht]
    ring
  refine ⟨v,heq,?_⟩
  intro j
  change wkpCoordinateCLM (singleDerivIndex (m+1) j) v.val=_
  rw [heq,native_H1_cutoff_derivative,partialSquaredCutoff_smul]
  have hp : testFunctionLpTop (Ω := HalfSpace.upper (m+1)) η •
      (partialTestFunctionLpTop (Ω := HalfSpace.upper (m+1)) η j •
        wkpBaseCoordinateCLM T)=
      testFunctionLpTop (Ω := HalfSpace.upper (m+1))
        (nativeCutoffDerivativeProduct η j) • wkpBaseCoordinateCLM T := by
    rw [nativeCutoffDerivativeProduct_LpTop,← lpSMul_top_top_two_assoc]
  rw [hp]
  simp only [two_smul ℝ]

end WeightedCalderon.CriticalRegularity
