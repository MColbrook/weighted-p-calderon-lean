module
public import ActualClosedScalarGradientReading
public import ActualAmbientScalarClosedJet
public import FiniteCompactConvexJetHolderBudgets
public import ActualIteratedDerivativeHolderTransport
public import LocalFiniteOrderHalfspaceHolderScalarExtension

/-! A true closed-halfspace scalar derivative with an actual Ck,alpha
VECTOR reading constructs ONE compact ambient C(k+1),alpha scalar.
A genuine C1 scalar reflection is constructed first; its literal gradient
is identified by true within derivatives, then Native's SAME-scalar
top-Holder successor and the real finite-order scalar reflection apply.
No arbitrary vector integration or scalar higher-jet certificate.
Codex AI; attributed reviewed true scalar
reflection, Native actual scalar successor and Mathlib jet locality reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open scoped ContDiff Topology NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_ambient_finite_successor_scalar_of_true_closed_gradient
    (k : ℕ) (P : X) (hP : P (Fin.last m)=0) (R : ℝ) (hR : 0<R)
    (v : X → ℝ) (hv : Continuous v) (G : X → X) (hG : ContDiff ℝ k G)
    (C a : ℝ≥0) (ha0 : 0<a) (ha1 : a<1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k G)
      (closedBall P R∩{x | 0≤x (Fin.last m)}))
    (hJet : ∀ x∈ball P R∩{x | 0≤x (Fin.last m)},
      HasFDerivWithinAt v (innerSL ℝ (G x)) {y | 0≤y (Fin.last m)} x) :
    ∃ (Z : X → ℝ) (A : ℝ≥0) (M : ℝ),
      ContDiff ℝ (k+1) Z ∧ HasCompactSupport Z ∧
      tsupport Z⊆ball P (R/8) ∧ HolderWith A a (iteratedFDeriv ℝ (k+1) Z) ∧
      EqOn Z v (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      EqOn (gradient Z) G (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      0≤M ∧ ∀ j≤k+1,∀ x,‖iteratedFDeriv ℝ j Z x‖≤M := by
  let H : Set X := {x | 0≤x (Fin.last m)}
  let K : Set X := closedBall P R∩H
  have hHClosed : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  have hHConvex : Convex ℝ H := by
    change Convex ℝ ((EuclideanSpace.proj (Fin.last m) : X →L[ℝ] ℝ).toLinearMap ⁻¹' Ici 0)
    exact (convex_Ici (0 : ℝ)).linear_preimage _
  have hK : IsCompact K := (isCompact_closedBall P R).of_isClosed_subset
    (isClosed_closedBall.inter hHClosed) inter_subset_left
  have hKConvex : Convex ℝ K := (convex_closedBall P R).inter hHConvex
  obtain ⟨M0,C0,hCap,hBudgets⟩ :=
    exists_actual_Ck_compact_convex_all_jet_holder_budgets k K hK hKConvex
      G hG C a ha1.le hTop
  have hGH : HolderOnWith C0 a G K :=
    (actual_holderOn_iteratedFDeriv_zero_iff G K C0 a).mp (hBudgets 0 (Nat.zero_le k))
  let J : X → X →L[ℝ] ℝ := fun x => innerSL ℝ (G x)
  have hJ : Continuous J := (innerSL ℝ).continuous.comp hG.continuous
  have hJHolder : HolderOnWith C0 a J (ball P R∩H) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    change ‖innerSL ℝ (G x)-innerSL ℝ (G y)‖≤_
    rw [←map_sub,innerSL_apply_norm]
    simpa only [dist_eq_norm] using
      hGH.dist_le ⟨ball_subset_closedBall hx.1,hx.2⟩ ⟨ball_subset_closedBall hy.1,hy.2⟩
  obtain ⟨Z0,A0,hZ0,hZ0Eq,hZ0Holder,hZ0P⟩ :=
    exists_actual_ambient_C1_scalar_of_closed_halfspace_jet
      P hP R hR v J hJ C0 a ha0 ha1 hJHolder hJet
  let U : Set X := ball P (R/8)
  let S : Set X := H∩U
  have hUR : U⊆ball P R := ball_subset_ball (by linarith only [hR])
  have hZ0V : EqOn Z0 v (U∩H) :=
    fun x hx => hZ0Eq ⟨ball_subset_closedBall hx.1,hx.2⟩
  have hZ0Gradient : EqOn (gradient Z0) G (U∩H) :=
    actual_closed_halfspace_scalar_gradient_reading (Fin.last m) U isOpen_ball
      Z0 v G hZ0 hZ0V (fun x hx => hJet x ⟨hUR hx.1,hx.2⟩)
  have hAgree : EqOn G (gradient Z0) S :=
    fun x hx => (hZ0Gradient ⟨hx.2,hx.1⟩).symm
  have hSUnique : UniqueDiffOn ℝ S :=
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (Fin.last m)).inter isOpen_ball
  have hSK : S⊆K := fun x hx => ⟨ball_subset_closedBall (hUR hx.2),hx.1⟩
  obtain ⟨hRelative,hTopS⟩ :=
    actual_relative_scalar_successor_with_top_holder S hSUnique k Z0 hZ0
      G hG hAgree S (Subset.refl _) C a (hTop.mono hSK)
  have hTopH : HolderOnWith C a
      (iteratedFDerivWithin ℝ (k+1) Z0 H) (H∩U) := by
    intro x hx y hy
    have hDx : iteratedFDerivWithin ℝ (k+1) Z0 S x=
        iteratedFDerivWithin ℝ (k+1) Z0 H x :=
      iteratedFDerivWithin_inter_open isOpen_ball hx.2
    have hDy : iteratedFDerivWithin ℝ (k+1) Z0 S y=
        iteratedFDerivWithin ℝ (k+1) Z0 H y :=
      iteratedFDerivWithin_inter_open isOpen_ball hy.2
    simpa only [hDx,hDy] using hTopS x hx y hy
  have hKSmallU : closedBall P (R/16)⊆U := by
    intro x hx
    have hd : dist x P≤R/16 := hx
    change dist x P<R/8
    linarith only [hd,hR]
  obtain ⟨V,Z,A,M,hV,hKV,hVU,hZ,hZc,hZU,hZZ0,hZH,hM,hBounds,hJets⟩ :=
    exists_actual_local_compact_finite_order_halfspace_holder_scalar_extension
      (Fin.last m) (k+1) (closedBall P (R/16)) U (isCompact_closedBall P (R/16))
        isOpen_ball hKSmallU Z0 hRelative C a ha1.le hTopH
  have hZv : EqOn Z v (V∩H) := by
    intro x hx
    exact (hZZ0 hx).trans (hZ0V ⟨hVU hx.1,hx.2⟩)
  have hZG : EqOn (gradient Z) G (V∩H) :=
    actual_closed_halfspace_scalar_gradient_reading (Fin.last m) V hV
      Z v G (hZ.of_le (by simp)) hZv
        (fun x hx => hJet x ⟨hUR (hVU hx.1),hx.2⟩)
  have hFinal : closedBall P (R/32)∩H⊆V∩H := by
    intro x hx
    refine ⟨hKV ?_,hx.2⟩
    have hd : dist x P≤R/32 := hx.1
    change dist x P≤R/16
    linarith only [hd,hR]
  exact ⟨Z,A,M,hZ,hZc,hZU,hZH,
    (fun x hx => hZv (hFinal hx)),(fun x hx => hZG (hFinal hx)),hM,hBounds⟩

end WeightedCalderon.CriticalRegularity
