module

public import NativeHalfspaceTangentialGreen
public import NativeNormalPrimitiveCross

/-! Exact mixed-cutoff potential cancellation, with the boundary trace RETAINED.
True smooth mixed coordinate derivatives commute. Actual compact native
graphs then give the precise normal-minus-tangential Green pairing for a
single H1 potential. No state trace, C0 gradient, vanishing potential,
reflected PDE or desired energy estimate is presumed.
Reuse pinned PDEAtlas coordinate Schwarz theorem and attributed actual
native graph/density/Green proofs. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem nativeCutoffDerivativeProduct_partial_comm {n : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (i j : Fin n) :
    PDE.partialDeriv j (nativeCutoffDerivativeProduct η i).toFun=
      PDE.partialDeriv i (nativeCutoffDerivativeProduct η j).toFun := by
  have heta : ContDiff ℝ ∞ η.toFun := η.contDiff
  have hDeta : ContDiff ℝ ∞ (fderiv ℝ η.toFun) := heta.fderiv_right (by simp)
  have hpi : ContDiff ℝ ∞ (PDE.partialDeriv i η.toFun) :=
    hDeta.clm_apply contDiff_const
  have hpj : ContDiff ℝ ∞ (PDE.partialDeriv j η.toFun) :=
    hDeta.clm_apply contDiff_const
  funext x
  change PDE.partialDeriv j (fun y => η.toFun y*PDE.partialDeriv i η.toFun y) x=
    PDE.partialDeriv i (fun y => η.toFun y*PDE.partialDeriv j η.toFun y) x
  rw [PDE.partialDeriv_mul (heta.differentiable (by simp) x)
    (hpi.differentiable (by simp) x),
    PDE.partialDeriv_mul (heta.differentiable (by simp) x)
      (hpj.differentiable (by simp) x)]
  rw [PDE.partialDeriv_partialDeriv_comm j i (heta.of_le (by simp)) x]
  ring

theorem native_halfspace_potential_cutoff_cross_green {m : ℕ}
    (P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) (hi : i≠Fin.last m) :
    let Vi := globalTestFunctionToUpperH1Linear m
      ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩
    let Vn := globalTestFunctionToUpperH1Linear m
      ⟨nativeCutoffDerivativeProduct η (Fin.last m),subset_univ _⟩
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,wkpBaseCoordinateCLM Vi⟫_ℝ-
      ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) P,wkpBaseCoordinateCLM Vn⟫_ℝ=
      -⟪trace m P,trace m Vi⟫_ℝ := by
  let Vi := globalTestFunctionToUpperH1Linear m
    ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩
  let Vn := globalTestFunctionToUpperH1Linear m
    ⟨nativeCutoffDerivativeProduct η (Fin.last m),subset_univ _⟩
  have hd :
      wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) Vi=
        wkpCoordinateCLM (singleDerivIndex (m+1) i) Vn := by
    apply Lp.ext
    have hl := halfspace_globalTest_coordinate_ae (nativeCutoffDerivativeProduct η i)
      (singleDerivIndex (m+1) (Fin.last m))
    have hr := halfspace_globalTest_coordinate_ae (nativeCutoffDerivativeProduct η (Fin.last m))
      (singleDerivIndex (m+1) i)
    filter_upwards [hl,hr] with x hx hy
    change wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) Vi x=_ at hx
    change wkpCoordinateCLM (singleDerivIndex (m+1) i) Vn x=_ at hy
    change wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) Vi x=
      wkpCoordinateCLM (singleDerivIndex (m+1) i) Vn x
    rw [hx,hy]
    simpa only [singleDerivIndex_toList,PDE.iteratedPartialDeriv] using
      congrFun (nativeCutoffDerivativeProduct_partial_comm η i (Fin.last m)) x
  have hn := native_halfspace_H1_normal_green P Vi
  have ht := native_halfspace_H1_tangential_green P Vn i hi
  rw [hd] at hn
  change ⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) P,wkpBaseCoordinateCLM Vi⟫_ℝ-
    ⟪wkpCoordinateCLM (singleDerivIndex (m+1) i) P,wkpBaseCoordinateCLM Vn⟫_ℝ=
    -⟪trace m P,trace m Vi⟫_ℝ
  linarith only [hn,ht]

end WeightedCalderon.CriticalRegularity
