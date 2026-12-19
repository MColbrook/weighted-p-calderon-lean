module

public import SmoothBallPoincare
public import SingularRegularTest
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates

/-! Literal H1 restrictions of genuine ambient smooth zero-trace tests.
The graph, its linearity and exact value-plus-gradient squared norm are
proved from actual Sobolev coordinates. The observation open set may cross
the physical boundary; the original test remains the same ambient function.
Reuse: PDEAtlas smooth graph construction, weak-derivative uniqueness and
Hilbert coordinate identity (Apache-2.0), and Mathlib L2 integrals.
New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} (D : SmoothBoundedDomain (m + 1))
    (V : Set (Space (m + 1))) (hV : IsOpen V)

 def testRestrictionFun (φ : SmoothTest D.carrier) : H¹(V) :=
  mkWkpSpaceOnOfContDiff (k := 1) (p := (2 : ENNReal)) (Ω := V)
    (φ : Space (m + 1) → ℝ) φ.contDiff φ.hasCompactSupport

 theorem testRestrictionFun_base (φ : SmoothTest D.carrier) :
    (wkpBaseCoordinateCLM (testRestrictionFun D V φ) : Space (m + 1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m + 1) V] (φ : Space (m + 1) → ℝ) := by
  simpa only [wkpBaseCoordinateCLM_apply, testRestrictionFun,
    baseIndex_toList, PDE.iteratedPartialDeriv] using
    mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal)) (Ω := V)
      (φ : Space (m + 1) → ℝ) φ.contDiff φ.hasCompactSupport (baseIndex (m + 1) 1)

 theorem testRestrictionFun_gradient (φ : SmoothTest D.carrier) :
    (wkpGradientCLM (testRestrictionFun D V φ) : Space (m + 1) → Space (m + 1))
      =ᵐ[SobolevSpace.domainMeasure (m + 1) V]
        gradient (φ : Space (m + 1) → ℝ) :=
  AnchoredBall.smoothGraph_gradient_ae V (φ : Space (m + 1) → ℝ)
    φ.contDiff φ.hasCompactSupport

 def testRestriction : SmoothTest D.carrier →ₗ[ℝ] H¹(V) where
  toFun := testRestrictionFun D V
  map_add' φ ψ := by
    apply wkpBaseCoordinateCLM_injective hV
    rw [map_add]
    apply Lp.ext
    filter_upwards [testRestrictionFun_base D V (φ + ψ),
      testRestrictionFun_base D V φ, testRestrictionFun_base D V ψ,
      Lp.coeFn_add (wkpBaseCoordinateCLM (testRestrictionFun D V φ))
        (wkpBaseCoordinateCLM (testRestrictionFun D V ψ))] with x hs hφ hψ ha
    exact hs.trans ((congrArg₂ (· + ·) hφ hψ).symm.trans ha.symm)
  map_smul' s φ := by
    apply wkpBaseCoordinateCLM_injective hV
    rw [map_smul]
    apply Lp.ext
    filter_upwards [testRestrictionFun_base D V (s • φ),
      testRestrictionFun_base D V φ,
      Lp.coeFn_smul s (wkpBaseCoordinateCLM (testRestrictionFun D V φ))]
      with x hs hφ hm
    exact hs.trans ((congrArg (s • ·) hφ).symm.trans hm.symm)

 theorem norm_testRestriction_sq (φ : SmoothTest D.carrier) :
    ‖testRestriction D V hV φ‖ ^ 2 =
      (∫ x in V, (φ x)^2) +
        ∫ x in V, ‖gradient (φ : Space (m + 1) → ℝ) x‖ ^ 2 := by
  let U := testRestriction D V hV φ
  have hnorm : ‖U‖ ^ 2 = ‖wkpBaseCoordinateCLM U‖ ^ 2 + ‖wkpGradientCLM U‖ ^ 2 := by
    rw [norm_wkpGradientCLM_sq_eq_sum_deriv_sq]
    exact ambient_norm_sq_eq_base_sq_add_sum_deriv_sq U.val
  have hb : ‖wkpBaseCoordinateCLM U‖ ^ 2 = ∫ x in V, (φ x)^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testRestrictionFun_base D V φ] with x hx
    change ⟪wkpBaseCoordinateCLM (testRestrictionFun D V φ) x, wkpBaseCoordinateCLM (testRestrictionFun D V φ) x⟫_ℝ = _
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hg : ‖wkpGradientCLM U‖ ^ 2 =
      ∫ x in V, ‖gradient (φ : Space (m + 1) → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testRestrictionFun_gradient D V φ] with x hx
    change ⟪wkpGradientCLM (testRestrictionFun D V φ) x, wkpGradientCLM (testRestrictionFun D V φ) x⟫_ℝ = _
    rw [hx, real_inner_self_eq_norm_sq]
  exact hnorm.trans (congrArg₂ (· + ·) hb hg)

end WeightedCalderon.SuperquadraticSource

end
