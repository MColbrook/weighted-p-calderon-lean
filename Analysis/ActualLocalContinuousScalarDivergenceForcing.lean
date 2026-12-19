module
public import ActualCompactCoordinateDivergenceSource
public import ActualNormalPrimitiveFlatHolder
public import SourceExtension
import Mathlib.Tactic
/-! A continuous scalar source is converted to an actual compact L2
normal divergence forcing, with the SAME Holder exponent on the true
closed halfball. The cutoff, all-H10 IBP and local source identity are
constructed. No derivative of the scalar source is assumed.
Pinned PDEAtlas directional IBP, Mathlib cutoffs and integrals, and
reviewed project primitive geometry are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_local_continuous_scalar_divergence_forcing
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (f : E→ℝ) (hf : Continuous f) {K γ : ℝ≥0} (hγ : γ≤1)
    (hHolder : HolderOnWith K γ f (nativeClosedUpperBall P (4*R)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hf0 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P R → f0 x=f x) :
    ∃ (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
      (Fread : E→ℝ) (C : ℝ≥0),
      (F : E→ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] Fread ∧
      HolderOnWith C γ Fread (nativeClosedUpperBall P R) ∧
      ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x∉ball P R → baseCoordCLM V x=0) →
        ⟪F,derivCoordCLM (PDE.Common.lastIndex (n := m+1)) V⟫_ℝ=
          ⟪f0,baseCoordCLM V⟫_ℝ := by
  classical
  obtain ⟨χ,Vχ,hχ,hχc,hχU,hVχ,hKVχ,hVχU,hOne,hRange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (closedBall P (2*R)) univ (isCompact_closedBall P (2*R)) isOpen_univ (subset_univ _)
  let ξ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ (⊤ : ℕ∞) :=
    ⟨χ,hχ,hχc,subset_univ _⟩
  let i := PDE.Common.lastIndex (n := m+1)
  let Q := actualCoordinatePrimitive i f
  have hOneBall (x : E) (hx : x∈ball P R) : ξ x=1 := by
    exact hOne (hKVχ (show x∈closedBall P (2*R) from
      le_trans (mem_ball.mp hx).le (by linarith only [hR])))
  have hDerZero (x : E) (hx : x∈ball P R) :
      PDE.partialDeriv i ξ.toFun x=0 := by
    have hEq : ξ.toFun =ᶠ[𝓝 x] (fun _ : E => (1:ℝ)) := by
      filter_upwards [hVχ.mem_nhds (hKVχ (show x∈closedBall P (2*R) from
        le_trans (mem_ball.mp hx).le (by linarith only [hR])))] with y hy
      exact hOne hy
    have hd : HasFDerivAt ξ.toFun (0 : E →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq hEq
    simp only [PDE.partialDeriv,hd.fderiv,ContinuousLinearMap.zero_apply]
  obtain ⟨F,g,hF,hg,hWeak⟩ :=
    exists_actual_compact_coordinate_divergence_source i f hf ξ
  let Fread : E→ℝ := fun x => -(ξ x*Q x)
  let C : ℝ≥0 := Real.toNNReal
    (R*(K : ℝ)*(2:ℝ)^(γ : ℝ)+(‖f P‖+(K : ℝ)*(4*R)^(γ : ℝ))*(2*R+1))
  have hQ : HolderOnWith C γ Q (nativeClosedUpperBall P R) :=
    actual_normal_primitive_holderOn_flat_halfball P hP hR f hf hγ hHolder
  have hFHolder : HolderOnWith C γ Fread (nativeClosedUpperBall P R) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hh := hQ.dist_le hx hy
    simpa only [Fread,hOneBall x hx.2,hOneBall y hy.2,one_mul,
      dist_eq_norm,neg_sub_neg,norm_sub_rev] using hh
  refine ⟨F,Fread,C,hF,hFHolder,?_⟩
  intro V hV
  rw [hWeak V,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg,hf0,hV] with x hgx hfx hVx
  by_cases hx : x∈ball P R
  · have hχx := hOneBall x hx
    have hdx := hDerZero x hx
    simp only [hgx,hχx,hdx,one_mul,zero_mul,add_zero,hfx hx]
  · simp only [hVx hx,inner_zero_right]

end WeightedCalderon.CriticalRegularity
