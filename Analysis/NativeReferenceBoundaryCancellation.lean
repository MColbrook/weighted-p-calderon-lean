module

public import NativeReferenceCrossChain
public import NativeNormalCutoffBalance

/-! Completed reference-potential cancellation in the native lower-level energy.
The squared-cutoff weak rows are constructed from actual smooth coordinate
derivatives. Completed normal and tangential Green identities then cancel
the BULK reference terms exactly. Both remaining boundary potentials are
retained, with their signs. No vanishing potential, unknown gradient C0,
reflected equation or energy estimate is assumed.
The genuine source primitive/level chain must instantiate the stated AE
rows; this generic identity is not an assumed analytic bridge.
Reuse attributed actual native graph, coordinate Leibniz and Green proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_squaredCutoff_weak_coordinate {m : ℕ}
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) :
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
    let Vi := globalTestFunctionToUpperH1Linear m
      ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩
    wkpCoordinateCLM (singleDerivIndex (m+1) i) V2=
      (2 : ℝ) • wkpBaseCoordinateCLM Vi := by
  let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
  let Vi := globalTestFunctionToUpperH1Linear m
    ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩
  have heta : ContDiff ℝ ∞ η.toFun := η.contDiff
  apply Lp.ext
  have h2 := halfspace_globalTest_coordinate_ae (squaredCutoff η)
    (singleDerivIndex (m+1) i)
  have hi := halfspace_globalTest_coordinate_ae (nativeCutoffDerivativeProduct η i)
    (baseIndex (m+1) 1)
  filter_upwards [h2,hi,Lp.coeFn_smul (2 : ℝ) (wkpBaseCoordinateCLM Vi)] with x hx hy hs
  change wkpCoordinateCLM (singleDerivIndex (m+1) i) V2 x=_ at hx
  change wkpBaseCoordinateCLM Vi x=_ at hy
  change wkpCoordinateCLM (singleDerivIndex (m+1) i) V2 x=
    ((2 : ℝ) • wkpBaseCoordinateCLM Vi) x
  rw [hx,hs]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hy]
  simp only [singleDerivIndex_toList,baseIndex_toList,PDE.iteratedPartialDeriv]
  change PDE.partialDeriv i (fun y => η.toFun y*η.toFun y) x=
    2*(η.toFun x*PDE.partialDeriv i η.toFun x)
  rw [PDE.partialDeriv_mul (heta.differentiable (by simp) x)
    (heta.differentiable (by simp) x)]
  ring

theorem native_halfspace_reference_bulk_cancellation {m : ℕ}
    (S T P : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (R : Fin (m+1)→WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (i : Fin (m+1)) (hi : i≠Fin.last m)
    (hchain : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x≠0 →
      ∀ j,wkpBaseCoordinateCLM S x*wkpCoordinateCLM (singleDerivIndex (m+1) j) T x=
        wkpBaseCoordinateCLM (R j) x-wkpCoordinateCLM (singleDerivIndex (m+1) j) P x) :
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩
    let Vi := globalTestFunctionToUpperH1Linear m
      ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩;
    -(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (R i)-
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (R (Fin.last m)),
        wkpBaseCoordinateCLM V2⟫_ℝ)+
      2*(⟪wkpBaseCoordinateCLM S,
        testFunctionLpTop (Ω := HalfSpace.upper (m+1)) (nativeCutoffDerivativeProduct η i) •
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T⟫_ℝ-
        ⟪wkpBaseCoordinateCLM S,
          testFunctionLpTop (Ω := HalfSpace.upper (m+1))
            (nativeCutoffDerivativeProduct η (Fin.last m)) •
            wkpCoordinateCLM (singleDerivIndex (m+1) i) T⟫_ℝ)=
      ⟪trace m (R i),trace m V2⟫_ℝ + 2 * (⟪trace m P,trace m Vi⟫_ℝ) := by
  have hc := native_halfspace_reference_cutoff_cross_of_primitive_chain S T P R η i hi hchain
  have hg := native_halfspace_position_curl_green (R i) (R (Fin.last m))
    (globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩) i hi
  rw [native_halfspace_squaredCutoff_weak_coordinate η (Fin.last m),
    native_halfspace_squaredCutoff_weak_coordinate η i] at hg
  simp only [inner_smul_right,Real.sqrt_eq_rpow] at hg
  dsimp only at hc hg ⊢
  linarith only [hc,hg]

end WeightedCalderon.CriticalRegularity
