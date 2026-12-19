module
public import FirstLogOriginalClosedDomainScalarMinimumLimit
public import NativeAffineExponentUpgrade
public import NativeOriginalWeakSolution
public import CanonicalCappedParameters
public import SmoothClosureW1p

/-! Genuine FIRST-log uniform ORIGINAL uncapped closed-domain C1/Holder family.
One exponent and actual scalar derivative/value budgets precede ALL smooth
compact logs with first jets bounded ONLY on Omega. The SAME paired scalar and
actual derivative limit, native minimum graph, ORIGINAL-p trace upgrade and
full weak Dirichlet uniqueness identify EVERY original solution. No cap,
regularity, convergence, extension or family-equicontinuity certificate.
Every p>1, including p=n and both p regimes. Codex AI,
attributed actual source/limit/native graph/trace and Mathlib proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_original_closed_domain_scalar_C1_holder_extension
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    (p : ℝ) (hp : 1 < p) (f0 : Space n → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ0 : 0 ≤ J0) (hJ1 : 0 ≤ J1) :
    ∃ (a A B M : ℝ≥0),0 < a ∧ a < 1 ∧
      ∀ b : Space n → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x∈D.carrier,|b x|≤J0) → (∀ x∈D.carrier,‖gradient b x‖≤J1) →
      ∃ F : Space n → ℝ,
        ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ HolderWith A a (fderiv ℝ F) ∧
        (∀ x,‖fderiv ℝ F x‖≤B) ∧
        (∀ x∈closure (D.carrier : Set (Space n)),‖F x‖≤M) ∧
        EqOn F f0 (frontier (D.carrier : Set (Space n))) ∧
        ∀ (u : Space n → ℝ) (g : Space n → Space n),
          IsWeakSolution D.carrier p (fun x => Real.exp (b x)) u g →
          SameTrace D.carrier p u f0 g (gradient f0) →
          F =ᵐ[volume.restrict (D.carrier : Set (Space n))] u ∧
          gradient F =ᵐ[volume.restrict (D.carrier : Set (Space n))] g := by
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
  obtain ⟨E,N,a,A,B,hE,hN,ha,ha1,hMinimum⟩ :=
    exists_first_log_uniform_original_closed_domain_scalar_minimum_graph_limit
      D hn p hp f0 hf0 J0 J1 hJ0 hJ1 canonicalCappedEpsilon canonicalCappedUpper
      canonicalCappedEpsilon_pos canonicalCappedEpsilon_le_one
      canonicalCappedUpper_ge_one canonicalCappedEpsilon_tendsto_zero
      canonicalCappedUpper_tendsto_infty
  have hProper : (D.carrier : Set (Space (m+1))) ≠ univ := by
    intro he
    exact NormedSpace.unbounded_univ ℝ (Space (m+1)) (he ▸ D.bounded)
  obtain ⟨P0,hP0⟩ := nonempty_frontier_iff.mpr ⟨D.nonempty,hProper⟩
  obtain ⟨r,hr,hClosure⟩ := D.bounded.closure.subset_closedBall_lt 0 P0
  let M : ℝ≥0 := ⟨‖f0 P0‖+(B : ℝ)*r,by positivity⟩
  refine ⟨a,A,B,M,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1
  obtain ⟨Q,W,F,hQBase,hQGrad,hW0,hWMem,hInt,hEnergy,hWCap,
      hFC,hFc,hFH,hFB,hWBase,hFGrad,hF0,hFlux⟩ :=
    hMinimum b hb hbc hb0 hb1
  have hγ : SmoothPositiveWeight D.carrier (fun x => Real.exp (b x)) :=
    ⟨⟨⊤,subset_univ _,hb.exp.contDiffOn⟩,fun x _ => Real.exp_pos (b x)⟩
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
      (∫ x,⟪((fun x => Real.exp (b x)) x*‖wkpGradientCLM Z x‖^(p-2)) • wkpGradientCLM Z x,
        gradient ψ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0 := by
    have he : (fun x =>
        ⟪((fun x => Real.exp (b x)) x*‖wkpGradientCLM Z x‖^(p-2)) • wkpGradientCLM Z x,
          gradient ψ.1.toFun x⟫_ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] fun x =>
        ⟪((fun x => Real.exp (b x)) x*‖wkpGradientCLM W x‖^(p-2)) • wkpGradientCLM W x,
          gradient ψ.1.toFun x⟫_ℝ := by
      filter_upwards [hZW] with x hx
      rw [hx]
    exact (integral_congr_ae he).trans (hFlux ψ).2
  obtain ⟨hSolution,hTrace⟩ :=
    original_weak_solution_of_native_compact_tests
      D hn p hp (fun x => Real.exp (b x)) hγ f0 P Z hPBase hPGrad hZ0 hZFlux
  have hZBase : (wkpBaseCoordinateCLM Z : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] F :=
    (hZRow (baseIndex (m+1) 1)).trans hWBase
  have hFGZ : gradient F =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] wkpGradientCLM Z :=
    hFGrad.trans hZW.symm
  have hValue : ∀ x∈closure (D.carrier : Set (Space (m+1))),‖F x‖≤M := by
    intro x hx
    have hD : ∀ y∈(univ : Set (Space (m+1))),DifferentiableAt ℝ F y :=
      fun y _ => hFC.differentiable (by norm_num) y
    have hMv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := F) (s := (univ : Set (Space (m+1))))
      hD (fun y _ => hFB y) (convex_univ) (mem_univ P0) (mem_univ x)
    have hd0 : dist x P0≤r := hClosure hx
    have hd : ‖x-P0‖≤r := by simpa only [dist_eq_norm] using hd0
    calc
      ‖F x‖ ≤ ‖F x-F P0‖+‖F P0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F x-F P0) (F P0)
      _ ≤ (B : ℝ)*‖x-P0‖+‖f0 P0‖ := by
        simpa only [hF0 hP0] using
          (add_le_add hMv (le_rfl : ‖F P0‖≤‖F P0‖))
      _ ≤ (B : ℝ)*r+‖f0 P0‖ := add_le_add (mul_le_mul_of_nonneg_left hd B.coe_nonneg) le_rfl
      _ = (M : ℝ) := by change (B : ℝ)*r+‖f0 P0‖=‖f0 P0‖+(B : ℝ)*r;ring
  refine ⟨F,hFC,hFc,hFH,hFB,hValue,hF0,?_⟩
  intro u g hu ht
  have hUnique := weakDirichlet_unique_of_smoothWeight D hn hγ hSolution hu
    (sameTrace_of_same_extension hp hSolution.2.1 hu.2.1 hfMem hTrace ht)
  exact ⟨hZBase.symm.trans hUnique.1,hFGZ.trans hUnique.2⟩

end WeightedCalderon.CriticalRegularity
