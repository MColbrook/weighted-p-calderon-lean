module
public import SourceOriginalFrontierScalarLimit
public import NativeAffineExponentUpgrade
public import NativeOriginalWeakSolution
public import CanonicalCappedParameters
public import SmoothClosureW1p

/-! SOURCE-ONLY original uncapped scalar boundary regularity. Genuine native
minimum-exponent compactness is upgraded to the ORIGINAL p graph and its actual
affine zero trace, for every p>1 including p>2 and p=n. The literal original
compact-test equation constructs the actual full weak solution. Original
Dirichlet uniqueness then identifies ONE compact global C1/Holder scalar with
EVERY actual original weak solution on an open collar of the ENTIRE frontier.
All constants and that scalar precede the arbitrary original solution.
No capped approximation, cap, trace upgrade, convergence, atlas, boundary
modulus or scalar extension is assumed. This is a collar statement; the entire
closed-domain assembly and coefficient-family uniformity remain separate.
Codex AI; attributed genuine exponent/trace, weak-solution, uniqueness and
source scalar compactness proofs reused without strengthening assumptions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem exists_original_weight_whole_frontier_actual_scalar_C1_holder_extension
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    ∃ (V : Set (Space n)) (a A B : ℝ≥0) (F : Space n → ℝ),
      IsOpen V ∧ frontier (D.carrier : Set (Space n)) ⊆ V ∧ 0 < a ∧ a < 1 ∧
      ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      HolderWith A a (fderiv ℝ F) ∧ (∀ x,‖fderiv ℝ F x‖ ≤ B) ∧
      EqOn F f0 (frontier (D.carrier : Set (Space n))) ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ u g →
        SameTrace D.carrier p u f0 g (gradient f0) →
        F =ᵐ[SobolevSpace.domainMeasure n ((D.carrier : Set (Space n)) ∩ V)] u := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  letI := D.geometricAtlas
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := ⟨by
    simpa only [SobolevSpace.domainMeasure,Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨E,N,O,a,A,B,Q,W,F,hE,hN,hO,hFrontier,ha,ha1,hQBase,hQGrad,hW0,
      hWMem,hInt,hEnergy,hWCap,hFC,hFc,hFH,hFB,hWBase,hF0,hFlux⟩ :=
    exists_source_original_whole_frontier_scalar_minimum_graph_limit
      D hn p hp γ hγ f0 hf0 canonicalCappedEpsilon canonicalCappedUpper
      canonicalCappedEpsilon_pos canonicalCappedEpsilon_le_one
      canonicalCappedUpper_ge_one canonicalCappedEpsilon_tendsto_zero
      canonicalCappedUpper_tendsto_infty
  have hfMem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space (m+1))) (subset_univ _) f0 hf0.contDiffOn
  let P := hfMem.toAtlasSobolev
  have hPBase : (wkpBaseCoordinateCLM P : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] f0 :=
    hfMem.toAtlasSobolev_value_ae
  have hPGrad : (wkpGradientCLM P : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] gradient f0 :=
    hfMem.toAtlasSobolev_gradient_ae
  have hPQ (b : DerivIndex (m+1) 1) :
      (wkpCoordinateCLM b P : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
          (wkpCoordinateCLM b Q : Space (m+1) → ℝ) := by
    rcases b.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · exact hPBase.trans hQBase.symm
    · filter_upwards [wkpGradientCLM_apply_ae P,wkpGradientCLM_apply_ae Q,
        hPGrad,hQGrad] with x hp' hq' hpf hqf
      exact (hp' i).symm.trans (by rw [hpf,hqf]) |>.trans (hq' i)
  obtain ⟨Z,hZ0,hZRow⟩ := exists_native_affine_minimum_exponent_upgrade
    hn D.bounded p hp Q W P hPQ hW0 hWMem
  have hZW := native_gradient_eq_ae_of_coordinate_eq_ae Z W hZRow
  have hZFlux (ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1)))) :
      (∫ x,⟪(γ x*‖wkpGradientCLM Z x‖^(p-2)) • wkpGradientCLM Z x,
        gradient ψ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0 := by
    have he : (fun x =>
        ⟪(γ x*‖wkpGradientCLM Z x‖^(p-2)) • wkpGradientCLM Z x,
          gradient ψ.1.toFun x⟫_ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] fun x =>
        ⟪(γ x*‖wkpGradientCLM W x‖^(p-2)) • wkpGradientCLM W x,
          gradient ψ.1.toFun x⟫_ℝ := by
      filter_upwards [hZW] with x hx
      rw [hx]
    exact (integral_congr_ae he).trans (hFlux ψ).2
  obtain ⟨hSolution,hTrace⟩ :=
    original_weak_solution_of_native_compact_tests
      D hn p hp γ hγ f0 P Z hPBase hPGrad hZ0 hZFlux
  have hZBase : (wkpBaseCoordinateCLM Z : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) ((D.carrier : Set (Space (m+1))) ∩ O)] F :=
    ((hZRow (baseIndex (m+1) 1)).filter_mono
      (ae_mono (domainMeasure_le inter_subset_left))).trans hWBase
  refine ⟨O,a,A,B,F,hO,hFrontier,ha,ha1,hFC,hFc,hFH,hFB,hF0,?_⟩
  intro u g hu ht
  have hUnique := (weakDirichlet_unique_of_smoothWeight D hn hγ hSolution hu
    (sameTrace_of_same_extension hp hSolution.2.1 hu.2.1 hfMem hTrace ht)).1
  exact hZBase.symm.trans
    (hUnique.filter_mono (ae_mono (domainMeasure_le inter_subset_left)))

end WeightedCalderon.CriticalRegularity
