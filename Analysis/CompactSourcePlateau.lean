module
public import MatrixSameCutoffSymmetry
public import CompactTestSources

/-! Literal compact smooth source and native cutoff pairings are fixed
by an ACTUAL plateau on their true support. These are equalities in the
real native L2 source/graph spaces, not a source-support certificate.
Codex AI; native Lp representatives,
true cutoff graphs and actual real multiplier reciprocity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem compactTestSource_fixed_by_actual_plateau
    (D : SmoothBoundedDomain (m+1))
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (φ : SmoothTest D.carrier) (hφ : tsupport (φ : Space (m+1) → ℝ)⊆N) :
    mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
      (compactTestSource D.carrier D.bounded φ)=
      compactTestSource D.carrier D.bounded φ := by
  apply Lp.ext
  filter_upwards [mulLpLeft_apply_ae
    (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
      (compactTestSource D.carrier D.bounded φ),
    testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) ψ,
    compactTestSource_ae D.carrier D.bounded φ] with x hm hψ hF
  rw [hm,hψ,hF]
  by_cases hx : x∈N
  · rw [hψone hx,one_mul]
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hφ ht))
    rw [hz,mul_zero]

theorem compactTestSource_cutoff_pairing_on_actual_plateau
    (D : SmoothBoundedDomain (m+1))
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (φ : SmoothTest D.carrier) (hφ : tsupport (φ : Space (m+1) → ℝ)⊆N)
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    ⟪compactTestSource D.carrier D.bounded φ,
      baseCoordCLM (cutoffH10 D.carrier.isOpen ψ u)⟫_ℝ=
    ⟪compactTestSource D.carrier D.bounded φ,baseCoordCLM u⟫_ℝ := by
  rw [baseCoordCLM_cutoffH10]
  change ⟪compactTestSource D.carrier D.bounded φ,
    testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ • baseCoordCLM u⟫_ℝ=_
  rw [←Lp.inner_lpSMul_left]
  change ⟪mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
    (compactTestSource D.carrier D.bounded φ),baseCoordCLM u⟫_ℝ=_
  rw [compactTestSource_fixed_by_actual_plateau D ψ N hψone φ hφ]

end WeightedCalderon.PhysicalExterior
