module

public import HalfspaceTangentialDatumAmplitude
public import HalfspaceLocalLowerTailTesting

/-! Genuine source tangential datum produces local lower-tail H10 tests.
The completed trace of the actual tangential derivative is identified
from true H2 zero affine trace, smooth datum weak uniqueness and actual
compact trace multiplication. A displayed LOWER value of the genuine
smooth datum on the compact face window therefore constructs the true
lower-tail H10 test, including EVERY exact weak row. No unknown gradient
C0, trace/representative certificate, global trace order or noncriticality
is assumed. This is the large-tangential-datum branch's actual test
admissibility; its numerical positive-collar iteration remains separate.
Proof reuse attributed Statement AI HalfspaceTangentialDatumAmplitude
actual trace decomposition and prior analytic local lower-tail construction.
Codex AI. 
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.Extension
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem native_halfspace_tangential_datum_cutoff_trace_ae
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (i : Fin (m+1)) (hi : i ≠ PDE.Common.lastIndex (n := m+1))
    (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
    (trace m (cutoffCLM θ (partialDerivCLM i (W+H))) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => θ.toFun (joinTangentialNormal (y,0))*
        PDE.partialDeriv i f (joinTangentialNormal (y,0)) := by
  let X := partialDerivCLM i (W+H)
  let Z := cutoffCLM θ X
  have hWi := halfspace_H2_tangential_partial_mem_H10 W hW i hi
  let U0 : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) :=
    cutoffH10 (HalfSpace.isOpen_upper (m+1)) θ ⟨partialDerivCLM i W,hWi⟩
  have hzero : trace m U0.val=0 := halfspace_Hilbert_trace_H10_eq_zero U0
  have hdecomp : Z=U0.val+cutoffCLM θ (partialDerivCLM i H) := by
    simp only [Z,X,map_add,U0,cutoffH10_apply_coe]
  have hFi : ContDiff ℝ ∞ (PDE.partialDeriv i f) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf [i]
  have hHi : (wkpBaseCoordinateCLM (partialDerivCLM i H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn (HalfSpace.isOpen_upper (m+1))
      (lowerOrderCLM (by omega : 1 ≤ 2) H) ((hf.of_le (by simp)).contDiffOn) hH i
  let τ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤ :=
    ⟨fun x => θ.toFun x*PDE.partialDeriv i f x,θ.contDiff.mul hFi,
      θ.hasCompactSupport.mul_right,subset_univ _⟩
  let τG : GlobalTestFunction m := ⟨τ,subset_univ _⟩
  have hτbase : (wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m τG) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] τ.toFun := by
    rw [globalTestFunctionToUpperH1Linear_eq_mk]
    simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal))
        (Ω := HalfSpace.upper (m+1)) τ.toFun τ.contDiff τ.hasCompactSupport (baseIndex (m+1) 1)
  have hτEq : cutoffCLM θ (partialDerivCLM i H)=globalTestFunctionToUpperH1Linear m τG := by
    apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
    apply Lp.ext
    filter_upwards [cutoffCLM_base_apply_ae θ (partialDerivCLM i H),hHi,hτbase] with x hx hix hτx
    change wkpBaseCoordinateCLM (cutoffCLM θ (partialDerivCLM i H)) x=
      wkpBaseCoordinateCLM (globalTestFunctionToUpperH1Linear m τG) x
    exact hx.trans ((congrArg (fun t : ℝ => θ.toFun x*t) hix).trans hτx.symm)
  have htrace : trace m Z=globalTestFunctionBoundaryLinear m τG := by
    rw [hdecomp,map_add,hzero,zero_add,hτEq,trace_smooth]
  rw [htrace]
  exact globalTestFunctionBoundaryLinear_apply_ae m τG

theorem exists_actual_tangential_datum_lower_tail_H10
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hW : lowerOrderCLM (by omega : 1 ≤ 2) W ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (i : Fin (m+1)) (hi : i ≠ PDE.Common.lastIndex (n := m+1))
    (η θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) (k : ℝ)
    (hθ : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      θ.toFun (joinTangentialNormal (y,0))=1)
    (hdatum : ∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
      k ≤ PDE.partialDeriv i f (joinTangentialNormal (y,0))) :
    ∃ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (wkpBaseCoordinateCLM v.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          (fun x => η.toFun x^2*max (k-wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x) 0) ∧
      ∀ l : Fin (m+1),
        (wkpCoordinateCLM (singleDerivIndex (m+1) l) v.val :
          EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
            fun x => if wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x<k then
              -(η.toFun x^2*wkpCoordinateCLM (singleDerivIndex (m+1) l) (partialDerivCLM i (W+H)) x)+
                2*η.toFun x*PDE.iteratedPartialDeriv [l] η.toFun x*
                  (k-wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x)
              else 0 := by
  apply exists_halfspace_H10_squaredCutoff_lower_tail_on_face_window
  filter_upwards [native_halfspace_tangential_datum_cutoff_trace_ae W H hW f hf hH i hi θ,
    halfspace_Hilbert_trace_cutoff_ae θ (partialDerivCLM i (W+H))] with y hd hc
  intro hηy
  rw [hθ y hηy,one_mul] at hd hc
  exact (hdatum y hηy).trans_eq (hd.symm.trans hc)

end WeightedCalderon.CriticalRegularity
