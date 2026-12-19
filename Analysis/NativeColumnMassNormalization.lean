module
public import PointLaplaceOrderAt
public import NativeMetricGreenPointEuclidean
public import NativeDistributionRestriction
import Mathlib.Tactic

/-! A genuine locally-L1 punctured reading cannot carry an incorrect source
mass once its operator is proved to be a point mass. The difference from the
actual native point inverse is point-supported; the proved elliptic point-order
criterion rules out a nonzero pure-value source. No column law is assumed.
The growth-to-point-mass step is separate. New AI proof Codex AI;
root's independently reviewed arbitrary-point criterion and native operators
retain their existing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric CalderonN
open WeightedCalderon.GreenSource
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem native_point_support_of_punctured_restriction_zero
    {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) (D : 𝓓'(Ω,ℝ))
    (hD : D.comp (TestFunction.monoCLM ℝ :
      𝓓(⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ {q},
        Ω.isOpen.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) = 0) :
    ∀ phi : 𝓓(Ω,ℝ),(phi : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[nhds q] 0 → D phi = 0 := by
  intro phi hphi
  let O : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
  have hq : q ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mpr hphi
  let psi : 𝓓(O,ℝ) :=
    ⟨phi,phi.contDiff,phi.hasCompactSupport,fun x hx =>
      ⟨phi.tsupport_subset hx,fun he => hq ((mem_singleton_iff.mp he) ▸ hx)⟩⟩
  have he : (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) psi = phi := by
    rw [← enlargeNativeTest_eq_monoCLM (show O ≤ Ω from sdiff_subset)]
    ext x
    rfl
  have hz := congrArg (fun F : 𝓓'(O,ℝ) => F psi) hD
  change D ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) psi) = 0 at hz
  rw [he] at hz
  exact hz

variable {m : ℕ}
local instance : NeZero (m+1) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem native_column_source_mass_eq_one
    (Ω : Opens E) (q : E) (hq : q ∈ (Ω : Set E))
    (g : MetricField (m+1)) (hg : SmoothMetric (Ω : Set E) g)
    (U : 𝓓'(Ω,ℝ))
    (hU : ∀ phi : 𝓓(Ω,ℝ),
      U (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi) = phi q)
    (H : E → ℝ) (hH : LocallyIntegrableOn H (Ω : Set E))
    (hRead : U.comp (TestFunction.monoCLM ℝ :
      𝓓(⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩ H
        (volume.restrict ((Ω : Set E) \ {q})) ⊤)
    (c : ℝ) (hMass : ∀ phi : 𝓓(Ω,ℝ),
      Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
        (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi) = c*phi q) :
    c = 1 := by
  let O : Opens E := ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
  let V := Distribution.ofFun Ω H (volume.restrict (Ω : Set E)) ⊤
  let D : 𝓓'(Ω,ℝ) := U-V
  have hVr : V.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun O H (volume.restrict (O : Set E)) ⊤ :=
    native_ofFun_restrict O Ω sdiff_subset H (hH.mono_measure Measure.restrict_le_self)
  have hDr : D.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) = 0 := by
    ext phi
    have hu := congrArg (fun F : 𝓓'(O,ℝ) => F phi) hRead
    have hv := congrArg (fun F : 𝓓'(O,ℝ) => F phi) hVr
    change U ((TestFunction.monoCLM ℝ) phi) = _ at hu
    change V ((TestFunction.monoCLM ℝ) phi) = _ at hv
    change U ((TestFunction.monoCLM ℝ) phi)-V ((TestFunction.monoCLM ℝ) phi) = 0
    exact sub_eq_zero.mpr (hu.trans hv.symm)
  have hDs := native_point_support_of_punctured_restriction_zero Ω q D hDr
  obtain ⟨epsilon,hepsilon,hBall⟩ := Metric.isOpen_iff.mp Ω.isOpen q hq
  let K : Compacts E := ⟨closedBall q (epsilon/2),isCompact_closedBall _ _⟩
  have hKΩ : (K : Set E) ⊆ (Ω : Set E) :=
    (closedBall_subset_ball (half_lt_self hepsilon)).trans hBall
  have hKq : (K : Set E) ∈ nhds q := closedBall_mem_nhds q (half_pos hepsilon)
  let W : 𝓓_{K}(E,ℝ) →L[ℝ] ℝ :=
    D.comp (TestFunction.ofSupportedInCLM ℝ hKΩ)
  let Eval : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ :=
    { toFun := fun J => J.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let DJet : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ := (c-1) • Eval
  have hW (f : 𝓓_{K}(E,ℝ)) (hf : (f : E → ℝ) =ᶠ[nhds q] 0) : W f = 0 :=
    hDs (TestFunction.ofSupportedIn hKΩ f) hf
  have hInv (f : 𝓓_{K}(E,ℝ)) :
      W (CalderonPatch.compactLaplace Ω.isOpen hKΩ hg f) =
        DJet (compactSecondJetAt q f) := by
    let phi := TestFunction.ofSupportedIn hKΩ f
    have he : TestFunction.ofSupportedIn hKΩ
        (CalderonPatch.compactLaplace Ω.isOpen hKΩ hg f) =
        -(nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi) := by
      ext x
      change laplace g (f : E → ℝ) x =
        -((nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi) x)
      rw [nativeMetricNegativeTestCLM_apply,neg_neg]
      rfl
    change D (TestFunction.ofSupportedIn hKΩ
      (CalderonPatch.compactLaplace Ω.isOpen hKΩ hg f)) = (c-1)*f q
    rw [he,map_neg]
    change -(U (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi) -
      V (nativeMetricNegativeTestCLM (Nat.succ_pos m) Ω g hg phi)) = (c-1)*f q
    rw [hU,hMass]
    change -(f q-c*f q) = (c-1)*f q
    ring
  obtain ⟨d,hd⟩ := annihilator_eq_laplace_of_pointSupported_inverseAt
    q Ω.isOpen hKΩ hKq hg DJet W hW hInv
  let J : CalderonPatch.ScalarSecondJet (m+1) := (1,0,⟨0,by simp⟩)
  have he := congrArg (fun L : CalderonPatch.ScalarSecondJet (m+1) →ₗ[ℝ] ℝ => L J) hd
  have hLap : CalderonPatch.laplaceOnSecondJet g q J = 0 := by
    simp [CalderonPatch.laplaceOnSecondJet,CalderonPatch.secondJetHessian,
      CalderonPatch.secondJetGradient,J]
  change (c-1)*1 = d*CalderonPatch.laplaceOnSecondJet g q J at he
  rw [hLap,mul_zero,mul_one] at he
  linarith

end WeightedCalderon.DistributionRegularity
