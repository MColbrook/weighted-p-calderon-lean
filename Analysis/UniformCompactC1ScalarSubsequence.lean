module
public import UniformScalarJetLimitOnBall
public import SupportedC1HolderProduct
public import SmoothCompactHolderBounds
public import SecondOrderBallCutoffs

/-! A uniformly C1/Holder scalar family admits a genuine compact ambient scalar
C1/Holder subsequential limit on a smaller ball. The paired scalar/derivative
subsequence and actual derivative-limit theorem construct the local scalar
jet; a real supported scalar product gives ONE global compact C1 scalar.
All output derivative constants precede the sequence. No vector extension is
mistaken for a scalar gradient. Codex AI; attributed
actual compactness, Mathlib C1 criterion and supported scalar proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric TopologicalSpace
open scoped Topology NNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_compact_C1_holder_scalar_subsequence
    {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R)
    (M0 B C a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ A D : ℝ≥0,
      ∀ u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ j,ContDiff ℝ 1 (u j)) →
        (∀ j,‖u j P‖ ≤ M0) →
        (∀ j x,‖fderiv ℝ (u j) x‖ ≤ B) →
        (∀ j,HolderWith C a (fderiv ℝ (u j))) →
        ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
          StrictMono φ ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
          HolderWith A a (fderiv ℝ g) ∧ (∀ x,‖fderiv ℝ g x‖ ≤ D) ∧
          TendstoUniformlyOn (fun j => u (φ j)) g atTop (closedBall P (R/2)) ∧
          TendstoUniformlyOn (fun j => fderiv ℝ (u (φ j))) (fderiv ℝ g)
            atTop (closedBall P (R/2)) := by
  classical
  obtain ⟨D1,D2,hD1,hD2,hCut⟩ :=
    exists_ball_cutoffs_with_first_second_coordinate_bounds (n := n)
  obtain ⟨χ,hχSupp,hχOne,hχRange,hχD,hχDD⟩ :=
    hCut P (2*R/3) (3*R/4) (by positivity) (by linarith only [hR])
  have hχU : tsupport χ.toFun ⊆ ball P R :=
    hχSupp.trans (ball_subset_ball (by linarith only [hR]))
  obtain ⟨Cχ,Cχd,Mχ,Mχd,hχH,hχdH,hχM,hχdM⟩ :=
    exists_smooth_compact_scalar_cutoff_bounds χ.toFun χ.contDiff χ.hasCompactSupport a ha1
  let M : ℝ≥0 := ⟨(M0 : ℝ)+((B : ℝ)+(C : ℝ)*R^(a : ℝ))*R,by positivity⟩
  obtain ⟨A,hProduct⟩ := exists_uniform_supported_C1_holder_product
    (ball P R) isOpen_ball (convex_ball P R) χ.toFun
    (χ.contDiff.of_le (by simp)) χ.hasCompactSupport hχU
    Cχ Cχd Mχ Mχd M B C a ha1 hχH hχdH hχM hχdM
  refine ⟨A,Mχ*B+M*Mχd,?_⟩
  intro u hu hAnchor hDNorm hHolder
  obtain ⟨φ,v,J,hφ,hv,hJ,hValue,hJet,hJHolder,hJBound,hVBound,hDv⟩ :=
    exists_actual_uniform_scalar_jet_limit_on_ball P R hR.le M0 B C a ha ha1
      u hu hAnchor hDNorm hHolder
  have hvC1 : ContDiffOn ℝ 1 v (ball P R) := by
    change ContDiffOn ℝ ((0 : WithTop ℕ∞)+1) v (ball P R)
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (𝕜 := ℝ) (n := 0) isOpen_ball.uniqueDiffOn).mpr
    refine ⟨by simp,J,contDiffOn_zero.mpr hJ.continuousOn,?_⟩
    intro x hx
    exact (hDv x hx).hasFDerivWithinAt
  have hDf (x) (hx : x ∈ ball P R) : fderiv ℝ v x = J x := (hDv x hx).fderiv
  have hDfHolder : HolderOnWith C a (fderiv ℝ v) (ball P R) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    rw [hDf x hx,hDf y hy]
    simpa only [dist_eq_norm] using
      hJHolder.dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  have hVNorm (x) (hx : x ∈ ball P R) : ‖v x‖ ≤ M :=
    hVBound x (ball_subset_closedBall hx)
  have hDNormV (x) (hx : x ∈ ball P R) : ‖fderiv ℝ v x‖ ≤ B := by
    rw [hDf x hx]
    exact hJBound x (ball_subset_closedBall hx)
  obtain ⟨hg,hgc,hgNorm,hgHolder⟩ := hProduct v hvC1 hVNorm hDNormV hDfHolder
  let g := fun x => χ.toFun x*v x
  have hGerm (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBall P (R/2)) :
      g =ᶠ[nhds x] v := by
    have hxInner : x ∈ ball P (2*R/3) := by
      have hd : dist x P ≤ R/2 := hx
      change dist x P < 2*R/3
      linarith only [hd,hR]
    filter_upwards [isOpen_ball.mem_nhds hxInner] with y hy
    dsimp only [g]
    rw [hχOne y (ball_subset_closedBall hy),one_mul]
  have hSmall : closedBall P (R/2) ⊆ closedBall P R :=
    closedBall_subset_closedBall (by linarith only [hR])
  have hSmallOpen : closedBall P (R/2) ⊆ ball P R := by
    intro x hx
    exact (mem_closedBall.mp hx).trans_lt (by linarith only [hR])
  have hGermD (x) (hx : x ∈ closedBall P (R/2)) : fderiv ℝ g x = J x :=
    (hGerm x hx).fderiv_eq.trans (hDf x (hSmallOpen hx))
  refine ⟨φ,g,hφ,hg,hgc,hgHolder,hgNorm,?_,?_⟩
  · exact (hValue.mono hSmall).congr_right (fun x hx => (hGerm x hx).self_of_nhds.symm)
  · exact (hJet.mono hSmall).congr_right (fun x hx => (hGermD x hx).symm)

end WeightedCalderon.CriticalRegularity
