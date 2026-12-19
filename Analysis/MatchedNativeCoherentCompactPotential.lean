module

public import NativeCompactSourceCutoffIdentity
public import NativeSmoothEllipticityPointwise
public import PhysicalH10ResidualDensity
public import MatrixKernelPointSource
public import HomogeneousCollarKernelJets

/-!
# The SAME selected inverse is the true compact-source potential of S + K

The coherent residual family is held fixed throughout.  Its actual Morrey
zero-word reader supplies a smooth scalar and its TRUE L2 integral identity.
The source cutoff fixes the compact native forcing, and R=Q-S identifies the
SAME original Q state.  The native matrix kernel source law includes poles in
the forcing support; no off-support restriction is made here.
Reuse: actual matrix compact-source reader/kernel and coherent Morrey/Riesz
proofs, with their Mathlib/PDEAtlas Apache-2.0 attribution.  New AI assembly:
Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.PhysicalExterior

open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open WeightedCalderon.SobolevLift
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff InnerProductSpace Topology Distributions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
local notation "X" => Space (m+1)
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩

variable (D : SmoothBoundedDomain (m+1))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X) :=
  D.geometricAtlas
local notation "Y" => DerivLp (m+1) 2 (D.carrier : Set X)
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" =>
  WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" =>
  WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)

variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hEll : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))

local notation "S" => matrixDirichletSource (Nat.succ_pos m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hEll
local notation "R" => matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hEll Q
local notation "L" => baseCoordCLM.comp R
local notation "Kern" => actualMatrixSourceKernel D C hC hEll
  (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
local notation "μD" => SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)

include Q

/-- This statement is universal in the SAME coherent family A.  The actual
homogeneous-PDE factory constructs A and its hImage input in the companion
source theorem; no different kernel witness is substituted in this proof. -/
theorem exists_actual_matched_coherent_compact_potential
    (hSym : ∀ F H : Y, ⟪baseCoordCLM (R F),H⟫_ℝ =
      ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (ψ : SmoothTest (⊤ : Opens X))
    (N : Set X) (hN : IsOpen N) (hND : N⊆(D.carrier : Set X))
    (hψone : EqOn (ψ : X → ℝ) (fun _ => 1) N)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set X)))
    (hImage : ∀ j z, baseRepresentative (A j z)
      =ᵐ[μD] fun y => ψ.toFun y*z.val y)
    (f : SmoothTest D.carrier) (hSupport : tsupport (f : X → ℝ)⊆N) :
    ∃ v : X → ℝ, ContDiffOn ℝ ∞ v N ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) N]
        (baseCoordCLM (Q (nativeCompactTestSource (D.carrier : Set X)
          (globalizeNativeTest f))) : X → ℝ) ∧
      ∀ x∈N,
        Integrable (fun y => (Kern (x,y)+coherentImageKernelWord L A [] [] (x,y))*f y) μD ∧
        (∫ y,(Kern (x,y)+coherentImageKernelWord L A [] [] (x,y))*f y ∂μD)=v x := by
  let F : Y := compactTestSource D.carrier D.bounded f
  let e := morreyOperatorWord hmor hconj A []
  let z := readoutDenseMap L F
  let r : X → ℝ := fun x => e x z
  let hPoint := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hEll
  let s : X → ℝ := matrixSmoothSourceReading D C hC hEll hPoint f
  let v : X → ℝ := fun x => s x+r x
  have hCut : mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set X)) ψ) F=F :=
    actual_cutoff_fixes_domain_compact_source D N ψ hψone f hSupport
  have he : ContDiffOn ℝ ∞ e (closure (D.carrier : Set X)) :=
    morreyOperatorWord_contDiffOn_closure D.carrier.isOpen hmor hconj A
      (fun j k z => (hImage j z).trans (hImage k z).symm) []
  have hrSmooth : ContDiffOn ℝ ∞ r N :=
    (he.clm_apply contDiffOn_const).mono (hND.trans subset_closure)
  have hrRead : r =ᵐ[μD] fun x => ψ.toFun x*baseCoordCLM (R F) x := by
    exact (morreySourceBase_ae hmor hconj (by decide : 1≤0+1)
      (A 0) z).trans (hImage 0 z)
  have hrReadN : r =ᵐ[SobolevSpace.domainMeasure (m+1) N]
      (baseCoordCLM (R F) : X → ℝ) := by
    filter_upwards [hrRead.filter_mono (ae_mono (domainMeasure_le hND)),
      ae_restrict_mem hN.measurableSet] with x hx hxN
    rw [hx, show ψ.toFun x=1 from hψone hxN, one_mul]
  have hResidualIntegral (x : X) :
      Integrable (fun y => coherentImageKernelWord L A [] [] (x,y)*f y) μD ∧
      (∫ y,coherentImageKernelWord L A [] [] (x,y)*f y ∂μD)=r x := by
    have hi := coherentImageKernelWord_zero_integral L hSym ψ A hImage x F
    have hAE : (fun y => F y*coherentImageKernelWord L A [] [] (x,y))
        =ᵐ[μD] fun y => coherentImageKernelWord L A [] [] (x,y)*f y := by
      filter_upwards [compactTestSource_ae D.carrier D.bounded f] with y hy
      change F y=f y at hy
      rw [hy]
      ring
    refine ⟨hi.1.congr hAE, ?_⟩
    calc
      _ = ∫ y,F y*coherentImageKernelWord L A [] [] (x,y) ∂μD :=
        (integral_congr_ae hAE).symm
      _ = _ := hi.2
      _ = r x := by rw [hCut]
  have hs := matrixSmoothSourceReading_spec D C hC hEll hPoint f
  have hSum : S F+R F=Q F := by
    change S F+(Q F-S F)=Q F
    abel
  have hBaseSum : baseCoordCLM (S F)+baseCoordCLM (R F)=baseCoordCLM (Q F) := by
    rw [←map_add, hSum]
  have hNativeSum := Lp.coeFn_add (baseCoordCLM (S F)) (baseCoordCLM (R F))
  rw [hBaseSum] at hNativeSum
  refine ⟨v, hs.1.contDiffOn.add hrSmooth, ?_, ?_⟩
  · rw [nativeCompactTestSource_eq_compactTestSource D f]
    filter_upwards [hs.2.2.1.filter_mono (ae_mono (domainMeasure_le hND)),
      hrReadN, hNativeSum.filter_mono (ae_mono (domainMeasure_le hND))] with x hsx hrx hnx
    exact (congrArg₂ (fun a b : ℝ => a+b) hsx hrx).trans hnx.symm
  · intro x hx
    have hn := matrixKernel_represents_every_compact_smooth_source D C hC hEll hPoint
      x (hND hx) f
    have hr := hResidualIntegral x
    refine ⟨(hn.1.add hr.1).congr (Filter.Eventually.of_forall (fun y => by
      change Kern (x,y)*f y+coherentImageKernelWord L A [] [] (x,y)*f y =
        (Kern (x,y)+coherentImageKernelWord L A [] [] (x,y))*f y
      ring)), ?_⟩
    calc
      _ = ∫ y,Kern (x,y)*f y+coherentImageKernelWord L A [] [] (x,y)*f y ∂μD :=
        integral_congr_ae (Filter.Eventually.of_forall (fun y => by ring))
      _ = (∫ y,Kern (x,y)*f y ∂μD)+
          (∫ y,coherentImageKernelWord L A [] [] (x,y)*f y ∂μD) :=
        integral_add hn.1 hr.1
      _ = s x+r x := congrArg₂ (fun a b : ℝ => a+b) hn.2 hr.2
      _ = v x := rfl

end WeightedCalderon.PhysicalExterior
