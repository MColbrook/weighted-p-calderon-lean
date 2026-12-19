module

public import MatchedNativeCoherentCompactPotential
public import CoherentResidualKernelColumnLaw
public import CompactSmoothMetricExtension

/-!
# One constructed residual kernel: column law AND true compact potentials

The nested cutoffs and coherent Morrey family are CONSTRUCTED once from the
actual residual homogeneous native PDE.  The SAME zero-word kernel has every
column law and represents the SAME selected Q on all compact smooth sources in
the inner window, including points in their supports.  No scalar reading or
parametric kernel certificate is an input.

The cutoff/family/column construction reuses the checked
ActualCompactHomogeneousColumnKernel strategy by Codex AI
Codex AI and the attributed actual homogeneous/PDEAtlas/Riesz
proofs.  New joint-witness assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.PhysicalExterior

open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff InnerProductSpace Topology Distributions

set_option autoImplicit false
set_option maxHeartbeats 4200000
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
local notation "μD" => SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)

variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hEll : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))

local notation "R" => matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hEll Q
local notation "L" => baseCoordCLM.comp R
local notation "Kern" => actualMatrixSourceKernel D C hC hEll
  (D.carrier : Set X) D.carrier.isOpen (subset_refl _)

include Q

theorem exists_actual_compact_matched_kernel_with_potentials
    (hSym : ∀ F H : Y, ⟪baseCoordCLM (R F),H⟫_ℝ =
      ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (K0 : Set X) (hK0 : IsCompact K0)
    (V : Set X) (hV : IsOpen V) (hKV : K0⊆V)
    (hVD : V⊆(D.carrier : Set X))
    (hR : ∀ F,∀ ρ : SmoothTest (⊤ : Opens X),
      tsupport ρ.toFun⊆V → ∀ w : H¹₀((D.carrier : Set X)),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D C hC 1))) (R F)
        (cutoffH10 D.carrier.isOpen ρ w)=0) :
    ∃ (η ψ : SmoothTest (⊤ : Opens X))
      (V0 N : Set X) (h0 : IsOpen V0) (hN : IsOpen N),
      K0⊆N ∧ N⊆V0 ∧ V0⊆V ∧
      tsupport η.toFun⊆V ∧ EqOn η.toFun (fun _ => 1) V0 ∧
      tsupport ψ.toFun⊆V0 ∧ EqOn ψ.toFun (fun _ => 1) N ∧
      (∀ x,0≤η.toFun x ∧ η.toFun x≤1) ∧
      (∀ x,0≤ψ.toFun x ∧ ψ.toFun x≤1) ∧
      ∃ A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
        W^{j+1,ENNReal.ofReal σ}((D.carrier : Set X)),
        (∀ j z,baseRepresentative (A j z)
          =ᵐ[μD] fun y => ψ.toFun y*z.val y) ∧
        let K := coherentImageKernelWord L A [] []
        ContDiffOn ℝ ∞ K (closure (D.carrier : Set X) ×ˢ closure (D.carrier : Set X)) ∧
        (∀ x y,K (x,y)=K (y,x)) ∧
        (∀ F : Y,
          (∀ x,Integrable (fun y => F y*K (x,y)) μD) ∧
          (fun x => ∫ y,F y*K (x,y) ∂μD) =ᵐ[μD]
            fun x => ψ.toFun x*baseCoordCLM (R
              (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set X)) ψ) F)) x) ∧
        (∀ (y : X) (φ : SmoothTest D.carrier),
          tsupport (φ : X → ℝ)⊆N →
          Integrable (fun x => K (x,y) *
            (-CalderonN.Elliptic.Lop (fun i j z => C z i j) φ x)) μD ∧
          (∫ x,K (x,y) *
            (-CalderonN.Elliptic.Lop (fun i j z => C z i j) φ x) ∂μD)=0) ∧
        ∀ (f : SmoothTest D.carrier), tsupport (f : X → ℝ)⊆N →
          ∃ v : X → ℝ, ContDiffOn ℝ ∞ v N ∧
            v =ᵐ[SobolevSpace.domainMeasure (m+1) N]
              (baseCoordCLM (Q (nativeCompactTestSource (D.carrier : Set X)
                (globalizeNativeTest f))) : X → ℝ) ∧
            ∀ x∈N,
              Integrable (fun y => (Kern (x,y)+K (x,y))*f y) μD ∧
              (∫ y,(Kern (x,y)+K (x,y))*f y ∂μD)=v x := by
  obtain ⟨η0,V0,hη,hηc,hηV,h0,hK0V0,h0V,hηone,hηrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      K0 V hK0 hV hKV
  obtain ⟨ψ0,N,hψ,hψc,hψ0,hN,hKN,hN0,hψone,hψrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      K0 V0 hK0 h0 hK0V0
  let η : SmoothTest (⊤ : Opens X) := ⟨η0,hη,hηc,subset_univ _⟩
  let ψ : SmoothTest (⊤ : Opens X) := ⟨ψ0,hψ,hψc,subset_univ _⟩
  obtain ⟨A,hImage,hKs,hKsym,hDeriv,hRep,hBoundary,hConormal⟩ :=
    actual_homogeneous_collar_exists_kernel_word_family
      D C hC R V hR η hηV V0 h0 hηone ψ hψ0 hSym
  refine ⟨η,ψ,V0,N,h0,hN,hKN,hN0,h0V,hηV,hηone,hψ0,hψone,
    hηrange,hψrange,A,hImage,?_⟩
  dsimp only
  refine ⟨hKs [] [],hKsym [] [],hRep,?_,?_⟩
  · intro y φ hφ
    exact coherentImageKernelWord_column_matrix_integral_zero
      D C hC R V hR ψ N hN (hN0.trans h0V) hψone A hImage [] y φ hφ
  · intro f hf
    exact exists_actual_matched_coherent_compact_potential
      D C hC hEll Q hSym ψ N hN (hN0.trans (h0V.trans hVD))
      hψone A hImage f hf

end WeightedCalderon.PhysicalExterior
