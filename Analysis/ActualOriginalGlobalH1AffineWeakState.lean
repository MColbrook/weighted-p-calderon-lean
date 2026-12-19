module
public import OriginalClosedDomainScalarExtension
public import ActualAmbientC1NativeAffineH1
public import ActualL2CompactToH10Equation
public import LocalWeakFlux
public import FluxContinuity
/-! The actual original all-p solution has a true GLOBAL native H1 affine
state and the original weighted weak equation for EVERY genuine H10 test.
The source-only closed-domain C1 scalar constructs the graph and trace;
true L2 flux integrability and compact-test density extend the ORIGINAL
p-equation. No inclusion of H10 into W0,1,p is asserted.
PDEAtlas graph/trace/density and Mathlib flux continuity reuse.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_original_actual_global_H1_affine_weak_state {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p) (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space (m+1) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (u : Space (m+1) → ℝ) (g : Space (m+1) → Space (m+1))
    (hu : IsWeakSolution D.carrier p γ u g) (ht : SameTrace D.carrier p u f0 g (gradient f0)) :
    ∃ (F : Space (m+1) → ℝ) (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))),
      ContDiff ℝ 1 F ∧ EqOn F f0 (frontier (D.carrier : Set (Space (m+1)))) ∧
      F =ᵐ[domainMeasure (m+1) D.carrier] u ∧
      gradient F =ᵐ[domainMeasure (m+1) D.carrier] g ∧
      (wkpBaseCoordinateCLM U : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] F ∧
      (wkpGradientCLM U : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure (m+1) D.carrier] gradient F ∧
      (wkpBaseCoordinateCLM G : Space (m+1) → ℝ) =ᵐ[domainMeasure (m+1) D.carrier] f0 ∧
      (wkpGradientCLM G : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure (m+1) D.carrier] gradient f0 ∧
      U-G ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := (D.carrier : Set (Space (m+1)))) ∧
      ∀ V : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (fun x => ⟪flux p (γ x) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ)
          (domainMeasure (m+1) D.carrier) ∧
        (∫ x,⟪flux p (γ x) (wkpGradientCLM U x),
          wkpGradientCLM (V : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) x⟫_ℝ
            ∂domainMeasure (m+1) D.carrier) = 0 := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  letI : IsFiniteMeasure (domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := ⟨by
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := (volume : Measure (Space (m+1))))⟩
  obtain ⟨F,a,A,M,N,_,_,hF,_,_,_,_,hBoundary,hAny⟩ :=
    exists_original_weight_actual_closed_domain_scalar_C1_holder_extension D hn p hp γ hγ f0 hf0
  obtain ⟨hFu,hFg⟩ := hAny u g hu ht
  obtain ⟨U,G,hUF,hUG,hG,hGG,hTrace⟩ :=
    exists_actual_native_H1_affine_graph_of_ambient_C1_boundary_values D F f0 hF
      (hf0.of_le (by simp)) hBoundary
  let qF : Space (m+1) → Space (m+1) := fun x => flux p (γ x) (gradient F x)
  have hGC : Continuous (gradient F) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ (Space (m+1))).symm (fderiv ℝ F x))
    exact (InnerProductSpace.toDual ℝ (Space (m+1))).symm.continuous.comp
      (hF.continuous_fderiv (by simp))
  obtain ⟨O,hKO,hγO⟩ := hγ.1
  have hγC : ContinuousOn γ (closure (D.carrier : Set (Space (m+1)))) := hγO.continuousOn.mono hKO
  have hQC : ContinuousOn qF (closure (D.carrier : Set (Space (m+1)))) := by
    have h := hγC.smul ((continuous_flux_unit p hp).comp_continuousOn hGC.continuousOn)
    change ContinuousOn (fun x => γ x • flux p 1 (gradient F x))
      (closure (D.carrier : Set (Space (m+1)))) at h
    simpa only [qF,Pi.smul_apply,Function.comp_apply,flux,one_mul,smul_smul] using! h
  obtain ⟨C,hC⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn hQC
  have hQM : AEStronglyMeasurable qF (domainMeasure (m+1) D.carrier) := by
    have h := hγ.aestronglyMeasurable.fun_smul
      ((continuous_flux_unit p hp).comp_aestronglyMeasurable hGC.aestronglyMeasurable)
    simpa only [qF,Pi.smul_apply,Function.comp_apply,flux,one_mul,smul_smul] using! h
  have hQF : MemLp qF 2 (domainMeasure (m+1) D.carrier) := by
    apply MemLp.of_bound hQM C
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  have hUGrad : (wkpGradientCLM U : Space (m+1) → Space (m+1))
      =ᵐ[domainMeasure (m+1) D.carrier] g := hUG.trans hFg
  have hQU : (fun x => flux p (γ x) (wkpGradientCLM U x))
      =ᵐ[domainMeasure (m+1) D.carrier] qF := by
    filter_upwards [hUG] with x hx
    rw [hx]
  have hQUM := hQF.ae_eq hQU.symm
  have hCompact (φ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1)))) :
      (∫ x,⟪flux p (γ x) (wkpGradientCLM U x),gradient φ.1.toFun x⟫_ℝ
        ∂domainMeasure (m+1) D.carrier) = 0 := by
    let ψ : SmoothTest D.carrier := ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
    calc
      _ = ∫ x,⟪flux p (γ x) (g x),gradient φ.1.toFun x⟫_ℝ
          ∂domainMeasure (m+1) D.carrier := by
        apply integral_congr_ae
        filter_upwards [hUGrad] with x hx
        rw [hx]
      _ = ∫ x : Space (m+1),⟪flux p (γ x) (g x),gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hout : x ∉ tsupport φ.1.toFun := fun hs => hx (φ.2 hs)
        change ⟪flux p (γ x) (g x),(InnerProductSpace.toDual ℝ (Space (m+1))).symm
          (fderiv ℝ φ.1.toFun x)⟫_ℝ = 0
        rw [fderiv_of_notMem_tsupport ℝ hout,map_zero,inner_zero_right]
      _ = 0 := hu.compact_test_flux_eq_zero D ψ
  exact ⟨F,U,G,hF,hBoundary,hFu,hFg,hUF,hUG,hG,hGG,hTrace,
    actual_native_H10_zero_flux_of_L2_compact_tests _ hQUM hCompact⟩

end WeightedCalderon.CriticalRegularity
