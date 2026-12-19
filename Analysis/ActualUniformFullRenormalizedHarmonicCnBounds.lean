module
public import ActualZeroFirstJetClosedBallBounds
public import ActualRenormalizedHarmonicOriginJets
public import Proof.CalderonN.DilationJetBounds
/-! FULL uniform C^N bounds for the literal affine-subtracted normalization,
including orders zero and one. The actual matching origin jets and the
genuine second-derivative bound imply the lower orders by convex mean value.
Higher orders reuse the attributed CalderonN dilation proof. All constants
and small-lambda restrictions precede ALL points/components/orders.
Manuscript D190; Codex AI. -/
@[expose] public noncomputable section
namespace CalderonN
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_uniform_full_renormalizedHarmonic_Cn_bound
    {dim : ℕ} [NeZero dim] {Ω K : Set (X dim)}
    (hΩ : IsOpen Ω) (h0 : (0:X dim)∈Ω) (hK : IsCompact K)
    {r : ℕ} {u : Fin r→X dim→ℝ}
    (hu : ∀ a,ContDiffOn ℝ ∞ (u a) Ω)
    (c : Fin r→ℝ) (L : Fin r→X dim→L[ℝ]ℝ)
    (hc : ∀ a,u a 0=c a) (hL : ∀ a,fderiv ℝ (u a) 0=L a) (N : ℕ) :
    ∃ C : ℝ,1≤C ∧ ∀ᶠ lam in 𝓝 (0:ℝ),0<lam→
      ∀ y∈K,lam • y∈Ω ∧ ∀ (a : Fin r) (j : ℕ),j≤N→
        ‖iteratedFDeriv ℝ j (renormalizedHarmonic (c a) (L a) (u a) lam) y‖≤C := by
  classical
  obtain ⟨R0,hR0⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun y : X dim => y) K)
  let R : ℝ := max |R0| 1
  have hR1 : 1≤R := le_max_right _ _
  have hR : 0≤R := zero_le_one.trans hR1
  let B : Set (X dim) := Metric.closedBall 0 R
  have hKB : K⊆B := by
    intro y hy
    have hNorm : ‖y‖≤R := (hR0 y hy).trans
      ((le_abs_self R0).trans (le_max_left _ _))
    simpa only [B,Metric.mem_closedBall,dist_zero_right] using hNorm
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBounds (j : Fin (N+1)) :
      ∃ C : ℝ,1≤C ∧ ∀ᶠ lam in 𝓝 (0:ℝ),0<lam→
        ∀ y∈B,lam • y∈Ω ∧ ∀ a : Fin r,
          ‖iteratedFDeriv ℝ (max j.val 2)
            (renormalizedHarmonic (c a) (L a) (u a) lam) y‖≤C :=
    exists_uniform_renormalizedHarmonic_jet_bound
      hΩ h0 hB hu c L (m := max j.val 2) (le_max_right _ _)
  choose C hC hNear using hBounds
  let CM : ℝ := 1+∑ j,C j
  have hCM : 1≤CM := le_add_of_nonneg_right
    (Finset.sum_nonneg (fun j _ => zero_le_one.trans (hC j)))
  have hCM0 : 0≤CM := zero_le_one.trans hCM
  have hCj (j : Fin (N+1)) : C j≤CM := by
    exact (Finset.single_le_sum (fun i _ => zero_le_one.trans (hC i))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  let CF : ℝ := CM*(1+R+R^2)
  have hFinalBase : CM≤CF := by
    dsimp [CF]
    nlinarith [mul_nonneg hCM0 (add_nonneg hR (sq_nonneg R))]
  have hFinalGrad : CM*R≤CF := by
    dsimp [CF]
    nlinarith [mul_nonneg hCM0 (by positivity : 0≤1+R^2)]
  have hFinalValue : CM*R^2≤CF := by
    dsimp [CF]
    nlinarith [mul_nonneg hCM0 (by positivity : 0≤1+R)]
  refine ⟨CF,hCM.trans hFinalBase,?_⟩
  have hAll : ∀ᶠ lam in 𝓝 (0:ℝ),∀ j : Fin (N+1),0<lam→
      ∀ y∈B,lam • y∈Ω ∧ ∀ a : Fin r,
        ‖iteratedFDeriv ℝ (max j.val 2)
          (renormalizedHarmonic (c a) (L a) (u a) lam) y‖≤C j :=
    Filter.eventually_all.mpr hNear
  filter_upwards [hAll] with lam hAllLam hLam y hy
  let j0 : Fin (N+1) := ⟨0,by omega⟩
  have hBΩ : ∀ z∈B,lam • z∈Ω := fun z hz => (hAllLam j0 hLam z hz).1
  refine ⟨hBΩ y (hKB hy),?_⟩
  intro a j hj
  by_cases hj2 : 2≤j
  · let ji : Fin (N+1) := ⟨j,by omega⟩
    have hJ := (hAllLam ji hLam y (hKB hy)).2 a
    have hOrder : max ji.val 2=j := max_eq_left hj2
    rw [hOrder] at hJ
    exact hJ.trans ((hCj ji).trans hFinalBase)
  · let v := renormalizedHarmonic (c a) (L a) (u a) lam
    have hSmooth : ∀ z∈B,ContDiffAt ℝ 2 v z := by
      intro z hz
      have hOpen : IsOpen {z : X dim | lam • z∈Ω} :=
        hΩ.preimage ((lam • ContinuousLinearMap.id ℝ (X dim)).continuous)
      exact ((contDiffOn_renormalizedHarmonic (hu a) (c a) (L a) lam).contDiffAt
        (hOpen.mem_nhds (hBΩ z hz))).of_le (by simp)
    have hSecond : ∀ z∈B,‖fderiv ℝ (fderiv ℝ v) z‖≤CM := by
      intro z hz
      calc
        ‖fderiv ℝ (fderiv ℝ v) z‖=
            ‖iteratedFDeriv ℝ 1 (fderiv ℝ v) z‖ :=
          (norm_iteratedFDeriv_one _).symm
        _=‖iteratedFDeriv ℝ 2 v z‖ := norm_iteratedFDeriv_fderiv
        _≤C j0 := by simpa only [v,j0,Nat.zero_max] using!
          (hAllLam j0 hLam z hz).2 a
        _≤CM := hCj j0
    have hOrigin := actual_renormalizedHarmonic_origin_jets
      hΩ h0 (hu a) (c a) (L a) (hc a) (hL a) lam
    have hLower := WeightedCalderon.actual_zero_first_jet_closed_ball_bounds
      R CM hR hCM0 v hSmooth hOrigin.1 hOrigin.2 hSecond y (hKB hy)
    have hjCases : j=0 ∨ j=1 := by omega
    rcases hjCases with rfl|rfl
    · rw [norm_iteratedFDeriv_zero]
      exact hLower.2.trans hFinalValue
    · rw [norm_iteratedFDeriv_one]
      exact hLower.1.trans hFinalGrad

end CalderonN
end
