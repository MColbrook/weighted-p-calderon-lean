module
public import InteriorVectorBallOscillation
public import PDE.Elliptic.Regularity.Coefficients.Restriction

/-! Geometric essential range decay for actual elliptic equations with
bounded VECTOR divergence forcing. The proved one-step error is K*R*M.
Quartering decreases this linear error by four; a slower contraction absorbs
it in the true nested actual weak equations. Attributed adaptation of
PDEAtlas Team's Apache-2.0 Forcing/RangeDecay.lean at the pinned commit;
all vector restriction and equation identities are proved, not supplied.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8500000

theorem exists_actual_vector_geometric_oscillation_decay
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ θ C : ℝ,0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (W : Set (EuclideanSpace ℝ (Fin n))),IsOpen W →
      ∀ A : Fin n → Fin n → DerivLp n ∞ W,
      (∀ i j,‖A i j‖ ≤ Λ) → AEUniformlyElliptic A α →
      AESymmetricCoefficient A →
      ∀ (F : Fin n → DerivLp n 2 W) (u : WkpSpaceOn n 1 2 W),
      (∀ v : H10SpaceOn n W,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ M : ℝ,0 ≤ M → (∀ j,∀ᵐ x ∂domainMeasure n W,‖F j x‖ ≤ M) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → ball z R ⊆ W →
      ∀ c N : ℝ,0 < N →
      (∀ᵐ x ∂volume.restrict (ball z R),|wkpBaseCoordinateCLM u x-c| ≤ N) →
      ∀ j : ℕ,∃ d : ℝ,
        ∀ᵐ x ∂volume.restrict (ball z ((1/4 : ℝ)^j*R)),
          |wkpBaseCoordinateCLM u x-d| ≤ θ^j*(N+C*R*M) := by
  obtain ⟨ρ,K,hρ,hρ1,hK,hdrop⟩ :=
    exists_actual_vector_ball_oscillation_contraction (n := n) hq2 hq hα hΛ
  let θ := (1+ρ)/2
  obtain ⟨hθ,hθ1,hgap⟩ : 0 < θ ∧ θ < 1 ∧ 0 < θ-ρ := by
    dsimp only [θ]
    exact ⟨by linarith,by linarith,by linarith⟩
  let C := K/(θ-ρ)
  have hC : 0 < C := div_pos hK hgap
  have hcancel : (θ-ρ)*C=K := by dsimp only [C];field_simp
  refine ⟨θ,C,hθ,hθ1,hC,?_⟩
  intro W hW A hA hEll hSym F u hu M hM hf z R hR hball c N hN hbound
  let T := N+C*R*M
  have hNM : N ≤ T := le_add_of_nonneg_right (by positivity)
  have hT : 0 < T := hN.trans_le hNM
  have hamp : K*R*M ≤ (θ-ρ)*T := by
    rw [←hcancel]
    linarith [mul_nonneg hgap.le hN.le]
  intro j
  induction j with
  | zero =>
      exact ⟨c,by simpa only [pow_zero,one_mul] using
        hbound.mono fun _ hx => hx.trans hNM⟩
  | succ j hj =>
      obtain ⟨d,hd⟩ := hj
      let s := ((1/4 : ℝ)^j*R)/2
      have hs : 0 < s := by positivity
      have hs2 : s*2=(1/4 : ℝ)^j*R := by dsimp only [s];ring
      have hsHalf : s*(1/2)=(1/4 : ℝ)^(j+1)*R := by
        dsimp only [s]
        rw [pow_succ]
        ring
      have hsR : s*2 ≤ R := by
        rw [hs2]
        exact mul_le_of_le_one_left hR.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hsub : ball z (s*2) ⊆ W := (ball_subset_ball hsR).trans hball
      let v : WkpSpaceOn n 1 2 (ball z (s*2)) :=
        restrictCLM isOpen_ball.measurableSet hsub u
      let B (i j : Fin n) := restrictDerivLp hsub (A i j)
      let g (j : Fin n) := restrictDerivLp hsub (F j)
      have hv := actual_vector_divergence_equation_restrict hW isOpen_ball hsub A F u hu
      have hBnorm (i j : Fin n) : ‖B i j‖ ≤ Λ :=
        (norm_restrictDerivLp_le hsub (A i j)).trans (hA i j)
      have hBsym : AESymmetricCoefficient B := by
        intro i k
        filter_upwards [restrictDerivLp_apply_ae hsub (A i k),
          restrictDerivLp_apply_ae hsub (A k i),
          (hSym i k).filter_mono (ae_mono (domainMeasure_le hsub))] with x hx hy hh
        change B i k x=B k i x
        rw [hx,hy,hh]
      have hg (i : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z (s*2)),‖g i x‖ ≤ M := by
        filter_upwards [restrictDerivLp_apply_ae hsub (F i),
          (hf i).filter_mono (ae_mono (domainMeasure_le hsub))] with x hx hb
        change ‖restrictDerivLp hsub (F i) x‖ ≤ M
        rwa [hx]
      have hrep : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict (ball z (s*2))] wkpBaseCoordinateCLM u :=
        restrictCLM_apply_ae isOpen_ball.measurableSet hsub u (baseIndex n 1)
      have hvBound : ∀ᵐ x ∂volume.restrict (ball z (s*2)),
          |wkpBaseCoordinateCLM v x-d| ≤ θ^j*T := by
        have hd' : ∀ᵐ x ∂volume.restrict (ball z (s*2)),
            |wkpBaseCoordinateCLM u x-d| ≤ θ^j*T := by rwa [hs2]
        filter_upwards [hrep,hd'] with x hx hb
        rwa [hx]
      obtain ⟨e,he⟩ := hdrop z s hs B hBnorm (hEll.restrict hsub) hBsym
        g v hv M hM hg d (θ^j*T) (mul_pos (pow_pos hθ _) hT) hvBound
      have hp : (1/4 : ℝ)^j ≤ θ^j := by
        apply pow_le_pow_left₀ (by norm_num)
        dsimp only [θ]
        linarith
      have hradius : s*2 ≤ θ^j*R := by
        rw [hs2]
        exact mul_le_mul_of_nonneg_right hp hR.le
      have herr : K*(s*2)*M ≤ θ^j*((θ-ρ)*T) := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hradius hK.le) hM
        have hb := mul_le_mul_of_nonneg_left hamp (pow_nonneg hθ.le j)
        linear_combination hh+hb
      have hsm : volume.restrict (ball z (s*(1/2))) ≤
          volume.restrict (ball z (s*2)) :=
        domainMeasure_le (ball_subset_ball
          (mul_le_mul_of_nonneg_left (by norm_num : (1/2 : ℝ) ≤ 2) hs.le))
      refine ⟨e,?_⟩
      rw [←hsHalf]
      filter_upwards [he,hrep.filter_mono (ae_mono hsm)] with x hx hr
      rw [hr] at hx
      refine hx.trans ?_
      change ρ*(θ^j*T)+K*(s*2)*M ≤ θ^(j+1)*T
      rw [pow_succ]
      linear_combination herr

end WeightedCalderon.CriticalRegularity
