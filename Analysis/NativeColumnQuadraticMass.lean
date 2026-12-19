module
public import NativeColumnMassNormalization
public import NativeMetricColumnIntegralBudget
public import PoleCutoffNativeSequence
public import PoleCutoffMetricBudget
import Mathlib.Tactic

/-! A genuine O(r^2) absolute column-mass bound forces the exact metric point
law. All shrinking tests and Laplacian budgets are constructed. The residual is
proved to be a scalar point mass, and the actual canonical point inverse plus
elliptic point-order criterion fixes its coefficient to one.
The displayed quadratic growth is an analytic input, derived from the power
bound in the native Green caller; no point law or point mass is a certificate.
New AI proof Codex AI; attributed native and point-order tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem native_metric_negative_test_tsupport_subset
    (Ω : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (Ω : Set E) g)
    (phi : 𝓓(Ω,ℝ)) :
    tsupport (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi : E → ℝ)
      ⊆ tsupport (phi : E → ℝ) := by
  have he :
      (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi : E → ℝ) =
        -(laplace g phi) := by
    funext x
    exact nativeMetricNegativeTestCLM_apply (Nat.succ_pos m) Ω g hg phi x
  rw [he,tsupport_neg]
  exact tsupport_laplace_subset g phi

theorem native_column_point_law_of_quadratic_mass
    (Ω : Opens E) (g : MetricField (m+1)) (hg : SmoothMetric (Ω : Set E) g)
    (q : E) (hq : q∈(Ω : Set E))
    (U : 𝓓'(Ω,ℝ))
    (hU : ∀ phi : 𝓓(Ω,ℝ),
      U (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi)=phi q)
    (H : E → ℝ) (hH : LocallyIntegrableOn H (Ω : Set E))
    (hRead : U.comp (TestFunction.monoCLM ℝ :
      𝓓(⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩ H
        (volume.restrict ((Ω : Set E) \ {q})) ⊤)
    (R : ℝ) (hR : 0<R) (hR1 : R≤1)
    (hBall : closedBall q R ⊆ (Ω : Set E))
    (M : ℝ) (hM : 0≤M)
    (hMass : ∀ r : ℝ,0<r → r≤R →
      (∫ x in closedBall q r,|H x|)≤M*r^2) :
    ∀ phi : 𝓓(Ω,ℝ),
      Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
        (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi)=phi q := by
  let V : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
  let L := nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg
  let F : 𝓓'(Ω,ℝ) := V.comp L
  let D : 𝓓'(Ω,ℝ) := U-V
  let O : Opens E := ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
  have hVr : V.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O H (volume.restrict (O : Set E)) ⊤ :=
    native_ofFun_restrict O Ω sdiff_subset H (hH.mono_measure Measure.restrict_le_self)
  have hDr : D.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ))=0 := by
    ext phi
    change U ((TestFunction.monoCLM ℝ) phi)-V ((TestFunction.monoCLM ℝ) phi)=0
    have hu := congrArg (fun W : 𝓓'(O,ℝ) => W phi) hRead
    have hv := congrArg (fun W : 𝓓'(O,ℝ) => W phi) hVr
    exact sub_eq_zero.mpr (hu.trans hv.symm)
  have hDs := native_point_support_of_punctured_restriction_zero Ω q D hDr
  have hFs : ∀ phi : 𝓓(Ω,ℝ),(phi : E → ℝ)=ᶠ[nhds q] 0 → F phi=0 := by
    intro phi hz
    have hnot : q∉tsupport (phi : E → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    have hLnot : q∉tsupport (L phi : E → ℝ) :=
      fun h => hnot (native_metric_negative_test_tsupport_subset Ω g hg phi h)
    have hdz := hDs (L phi) (notMem_tsupport_iff_eventuallyEq.mp hLnot)
    have hu := hU phi
    have hval : phi q=0 := hz.self_of_nhds
    change U (L phi)-V (L phi)=0 at hdz
    change V (L phi)=0
    change U (L phi)=phi q at hu
    linarith
  obtain ⟨beta,hb,hbc,hbs,hb1,C,hC,hCb⟩ :=
    exists_unit_cutoff_with_uniform_jets (n := m+1)
  obtain ⟨r,chi,hrlim,hr,hchi,hchi1,hchis⟩ :=
    exists_native_poleCutoff_sequence Ω q R hR hBall beta hb hbs hb1
  have hbound : ∀ phi : 𝓓(Ω,ℝ),phi q=0 →
      ∃ A : ℝ,∀ k,‖F (localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi)‖
        ≤ A*r k := by
    intro phi hphi
    obtain ⟨A,hA,hAlap⟩ := exists_cancelled_poleCutoff_metric_laplace_bound
      Ω.isOpen (isCompact_closedBall q R) hBall hg
      beta hb hbs C hC hCb phi phi.contDiff phi.hasCompactSupport
    refine ⟨A*M,fun k => ?_⟩
    let psi : 𝓓(Ω,ℝ) :=
      localNativeTestProduct Ω (chi k) (chi k).contDiff.contDiffOn phi
    let zeta : 𝓓(Ω,ℝ) := r k • psi
    have hzeta : (zeta : E → ℝ) =
        fun y => r k*(phi y*poleCutoff beta q (r k) y) := by
      funext y
      change r k*(phi y*chi k y)=_
      rw [congrFun (hchi k) y]
    have hzs : tsupport (zeta : E → ℝ)⊆closedBall q (r k) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      by_contra hn
      have hz : chi k x=0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hn (hchis k h))
      apply hx
      change r k*(phi x*chi k x)=0
      rw [hz,mul_zero,mul_zero]
    have hsmall : closedBall q (r k)⊆closedBall q R :=
      closedBall_subset_closedBall (hr k).2
    have hLp (x : E) (hx : x∈closedBall q (r k)) :
        |laplace g zeta x|≤A := by
      rw [hzeta]
      exact hAlap q hphi (r k) (hr k).1 ((hr k).2.trans hR1) x (hsmall hx)
    have hact := native_metric_ofFun_action_compact_bound
      (Nat.succ_pos m) Ω g hg H hH zeta (closedBall q (r k))
      (isCompact_closedBall _ _) (hsmall.trans hBall) hzs A hA hLp
    have hcontrol : ‖F zeta‖≤A*M*(r k)^2 := by
      exact hact.trans ((mul_le_mul_of_nonneg_left
        (hMass (r k) (hr k).1 (hr k).2) hA).trans_eq (by ring))
    have hscale : ‖F zeta‖=r k*‖F psi‖ := by
      change ‖F (r k • psi)‖=_
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (hr k).1]
    change ‖F psi‖≤(A*M)*r k
    apply (mul_le_mul_iff_of_pos_left (hr k).1).mp
    rw [← hscale]
    exact hcontrol.trans_eq (by ring)
  obtain ⟨c,hc⟩ := native_point_supported_eq_point_mass_of_shrinking_test_bound
    Ω q F hFs chi hchi1 r hrlim hbound
  have hc1 : c=1 :=
    native_column_source_mass_eq_one Ω q hq g hg U hU H hH hRead c hc
  intro phi
  have h := hc phi
  rw [hc1,one_mul] at h
  exact h

end WeightedCalderon.DistributionRegularity
