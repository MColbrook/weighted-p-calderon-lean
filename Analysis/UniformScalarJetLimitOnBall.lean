module
public import UniformScalarJetWindows
public import ClosedConvexNonexpansiveRetraction

/-! A genuine scalar/gradient pair subsequence yields ONE actual scalar limit
and its true derivative on a real open ball. The continuous ambient auxiliary
fields are constructed using an ACTUAL nonexpansive closed-ball retraction;
the actual uniform scalar/jet limits identify the scalar derivative through
Mathlib's derivative-limit theorem. The same derivative Holder constant and
norm bounds pass to the limit. We do not call the projected scalar C1 outside
that open ball. Codex AI; attributed Riesz,
projection, Arzela-Ascoli and derivative-limit proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_scalar_jet_limit_on_ball
    {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 ≤ R)
    (M0 B C a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ j,ContDiff ℝ 1 (u j))
    (hAnchor : ∀ j,‖u j P‖ ≤ M0)
    (hDNorm : ∀ j x,‖fderiv ℝ (u j) x‖ ≤ B)
    (hHolder : ∀ j,HolderWith C a (fderiv ℝ (u j))) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      StrictMono φ ∧ Continuous v ∧ Continuous J ∧
      TendstoUniformlyOn (fun j => u (φ j)) v atTop (closedBall P R) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (u (φ j))) J atTop (closedBall P R) ∧
      HolderOnWith C a J (closedBall P R) ∧
      (∀ x ∈ closedBall P R,‖J x‖ ≤ B) ∧
      (∀ x ∈ closedBall P R,
        ‖v x‖ ≤ (M0 : ℝ)+((B : ℝ)+(C : ℝ)*R^(a : ℝ))*R) ∧
      ∀ x ∈ ball P R,HasFDerivAt v (J x) x := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K := closedBall P R
  obtain ⟨F,hF,H,φ,hφ,hConv⟩ :=
    exists_actual_uniform_scalar_gradient_pair_subsequence P R hR M0 B C a ha ha1
      u hu hAnchor hDNorm hHolder
  obtain ⟨Q,hQK,hQEq,hQLip⟩ := exists_actual_nonexpansive_retraction_to_closed_convex
    K ⟨P,mem_closedBall_self hR⟩ isClosed_closedBall (convex_closedBall P R)
  let Qk : E → K := fun x => ⟨Q x,hQK x⟩
  have hQCont : Continuous Qk := hQLip.continuous.subtype_mk _
  have hQRestr (x : K) : Qk x = x := Subtype.ext (hQEq x.property)
  let v : E → ℝ := fun x => (H (Qk x)).1
  let J : E → E →L[ℝ] ℝ := fun x => innerSL ℝ (H (Qk x)).2
  have hv : Continuous v := (continuous_fst.comp H.continuous).comp hQCont
  have hJ : Continuous J :=
    (innerSL ℝ).continuous.comp ((continuous_snd.comp H.continuous).comp hQCont)
  have hPairUniform : TendstoUniformly (fun j (x : K) => F (φ j) x) H atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hConv
  have hFstUniform : TendstoUniformly (fun j (x : K) => (F (φ j) x).1)
      (fun x : K => (H x).1) atTop := by
    simpa only [Function.comp_def] using
      uniformContinuous_fst.comp_tendstoUniformly hPairUniform
  have hJetUniformK : TendstoUniformly
      (fun j (x : K) => innerSL ℝ (F (φ j) x).2)
      (fun x : K => innerSL ℝ (H x).2) atTop := by
    simpa only [Function.comp_def] using
      ((innerSL ℝ).uniformContinuous.comp uniformContinuous_snd).comp_tendstoUniformly
        hPairUniform
  have hRiesz (f : E → ℝ) (x : E) : innerSL ℝ (gradient f x) = fderiv ℝ f x := by
    change (InnerProductSpace.toDual ℝ E)
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)) = _
    exact (InnerProductSpace.toDual ℝ E).apply_symm_apply _
  have hValueUniform : TendstoUniformlyOn (fun j => u (φ j)) v atTop K := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    convert hFstUniform using 1
    · funext j x
      rw [hF]
    · funext x
      change (H (Qk (x : E))).1 = (H x).1
      rw [hQRestr x]
  have hJetUniform : TendstoUniformlyOn (fun j => fderiv ℝ (u (φ j))) J atTop K := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    convert hJetUniformK using 1
    · funext j x
      rw [hF]
      exact (hRiesz (u (φ j)) x).symm
    · funext x
      change innerSL ℝ (H (Qk (x : E))).2 = innerSL ℝ (H x).2
      rw [hQRestr x]
  have hHolderJ : HolderOnWith C a J K :=
    actual_holderOn_limit_of_pointwise_holder_family K
      (fun j => fderiv ℝ (u (φ j))) J C a
      (fun j => (hHolder (φ j)).holderOnWith K)
      (fun x hx => hJetUniform.tendsto_at hx)
  have hJBound : ∀ x ∈ K,‖J x‖ ≤ B := by
    intro x hx
    exact le_of_tendsto ((hJetUniform.tendsto_at hx).norm)
      (Filter.Eventually.of_forall (fun j => hDNorm (φ j) x))
  have hVBound : ∀ x ∈ K,
      ‖v x‖ ≤ (M0 : ℝ)+((B : ℝ)+(C : ℝ)*R^(a : ℝ))*R := by
    intro x hx
    apply le_of_tendsto ((hValueUniform.tendsto_at hx).norm)
    apply Filter.Eventually.of_forall
    intro j
    exact (actual_C1_holder_anchor_ball_bounds (u (φ j)) (hu (φ j))
      P R hR M0 B C a (hAnchor (φ j)) (hDNorm (φ j) P) (hHolder (φ j))).2 x hx
  have hDv : ∀ x ∈ ball P R,HasFDerivAt v (J x) x :=
    actual_scalar_derivative_of_uniform_actual_jet_limits (fun j => u (φ j))
      (fun j => (hu (φ j)).differentiable (by norm_num))
      v J P R hValueUniform hJetUniform
  exact ⟨φ,v,J,hφ,hv,hJ,hValueUniform,hJetUniform,hHolderJ,hJBound,hVBound,hDv⟩

end WeightedCalderon.CriticalRegularity
