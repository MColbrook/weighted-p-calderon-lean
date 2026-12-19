module
public import InteriorVectorUnitOscillation
public import InteriorVectorBallPullback

/-! True rescaled oscillation contraction for bounded VECTOR divergence loads.
The literal load pullback is s*F, and affine state normalization divides this
by the actual range N. If s*M <= delta*N, the genuine unit-ball theorem
contracts the range; otherwise the retained range is already controlled by
the LINEAR radius error. No derivative of F or scalar forcing is used.
Attributed adaptation of PDEAtlas BallOscillation/Forcing.Oscillation and
actual vector pullback/normalization proofs; Codex AI composition. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.MeanScaling
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8500000

theorem exists_actual_vector_ball_oscillation_contraction
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ ρ C : ℝ,0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (s : ℝ),0 < s →
      ∀ A : Fin n → Fin n → DerivLp n ∞ (ball z (s*2)),
      (∀ i j,‖A i j‖ ≤ Λ) → AEUniformlyElliptic A α →
      AESymmetricCoefficient A →
      ∀ (F : Fin n → DerivLp n 2 (ball z (s*2)))
        (u : WkpSpaceOn n 1 2 (ball z (s*2))),
      (∀ v : H10SpaceOn n (ball z (s*2)),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ M : ℝ,0 ≤ M →
      (∀ j,∀ᵐ x ∂domainMeasure n (ball z (s*2)),‖F j x‖ ≤ M) →
      ∀ c N : ℝ,0 < N →
      (∀ᵐ x ∂volume.restrict (ball z (s*2)),
        |wkpBaseCoordinateCLM u x-c| ≤ N) →
      ∃ d : ℝ,∀ᵐ x ∂volume.restrict (ball z (s*(1/2))),
        |wkpBaseCoordinateCLM u x-d| ≤ ρ*N+C*(s*2)*M := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : E) 2) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball
      (0 : E) (by norm_num))
  obtain ⟨δ,ρ,hδ,hδ1,hρ,hρ1,hdrop⟩ :=
    exists_actual_vector_unit_oscillation_contraction (n := n) hq2 hq hα hΛ
  let C := δ⁻¹
  have hC : 0 < C := inv_pos.mpr hδ
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro z s hs A hA hEll hSym F u hu M hM hf c N hN hbound
  have hsmall : volume.restrict (ball z (s*(1/2))) ≤
      domainMeasure n (ball z (s*2)) :=
    domainMeasure_le (ball_subset_ball
      (mul_le_mul_of_nonneg_left (by norm_num : (1/2 : ℝ) ≤ 2) hs.le))
  by_cases hForce : s*M ≤ δ*N
  · let A' (i j : Fin n) := nativeBallTopPullback z hs 2 (A i j)
    have hA'rep := fun i j => nativeBallTopPullback_ae z hs 2 (A i j)
    obtain ⟨D,hDell,hDnorm,hDrep⟩ :=
      exists_scaledBallCoefficientPullback z hs 2 A hEll hA
    obtain ⟨v,hvbase,hvder⟩ := exists_scaledBallSobolevPullback z hs 2 u
    choose g hg hgb using (fun j : Fin n =>
      exists_actual_scaled_ball_vector_load_component z hs 2 (F j) (hf j))
    have heq := actual_vector_divergence_equation_scaled_ball z hs 2 A F u hu
      A' g v hA'rep hg hvder
    have hA'D (i j : Fin n) : A' i j=D i j :=
      Lp.ext ((hA'rep i j).trans (hDrep i j).symm)
    have hA'Dfun : A'=D := by
      funext i j
      exact hA'D i j
    rw [hA'Dfun] at heq
    have hDsym : AESymmetricCoefficient D := by
      intro i j
      have hh := (ae_comp_ballHomeomorph_iff z hs 2 _).mpr (hSym i j)
      filter_upwards [hDrep i j,hDrep j i,hh] with y hx hy hz
      rw [hx,hy,hz]
    let w := N⁻¹ • (v-wkpConstant c)
    let G (j : Fin n) := N⁻¹ • g j
    have hw := actual_vector_divergence_affine_normalization D g v heq N⁻¹ c
    have hwrep := wkpBaseCoordinateCLM_smul_sub_constant_ae v N⁻¹ c
    have hwbound : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 2),
        |wkpBaseCoordinateCLM w y| ≤ 1 := by
      have hp := (ae_comp_ballHomeomorph_iff z hs 2
        (fun x => |wkpBaseCoordinateCLM u x-c| ≤ N)).mpr hbound
      filter_upwards [hwrep,hvbase,hp] with y hwv hvy hb
      change |wkpBaseCoordinateCLM w y| ≤ 1
      change wkpBaseCoordinateCLM w y=N⁻¹*(wkpBaseCoordinateCLM v y-c) at hwv
      rw [hwv,hvy,abs_mul,abs_of_pos (inv_pos.mpr hN)]
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN.le)).trans_eq
        (inv_mul_cancel₀ hN.ne')
    have hG (j : Fin n) : ∀ᵐ y ∂domainMeasure n (ball (0 : E) 2),
        ‖G j y‖ ≤ δ := by
      filter_upwards [Lp.coeFn_smul N⁻¹ (g j),hgb j] with y hy hb
      change G j y=N⁻¹ • g j y at hy
      rw [hy,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
      have hh : N⁻¹*(s*M) ≤ δ := by
        apply (mul_le_mul_of_nonneg_left hForce (inv_nonneg.mpr hN.le)).trans_eq
        field_simp [hN.ne']
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN.le)).trans hh
    obtain ⟨k,hk,hkBound⟩ := hdrop D hDnorm hDell hDsym G w hw hG hwbound
    have hhalf : volume.restrict (ball (0 : E) (1/2)) ≤
        domainMeasure n (ball (0 : E) 2) :=
      domainMeasure_le (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 2))
    have hvsmall : ∀ᵐ x ∂volume.restrict (ball z (s*(1/2))),
        |wkpBaseCoordinateCLM u x-(c+N*k)| ≤ ρ*N := by
      apply (ae_comp_ballHomeomorph_iff z hs (1/2) _).mp
      filter_upwards [hkBound,hwrep.filter_mono (ae_mono hhalf),
        hvbase.filter_mono (ae_mono hhalf)] with y hky hwy hvy
      change |wkpBaseCoordinateCLM w y-k| ≤ ρ at hky
      change wkpBaseCoordinateCLM w y=N⁻¹*(wkpBaseCoordinateCLM v y-c) at hwy
      have hid : wkpBaseCoordinateCLM u (ballHomeomorph z hs y)-(c+N*k)=
          N*(wkpBaseCoordinateCLM w y-k) := by
        rw [hwy,hvy]
        field_simp [hN.ne']
        <;> ring
      rw [hid,abs_mul,abs_of_pos hN]
      simpa only [mul_comm N ρ] using mul_le_mul_of_nonneg_left hky hN.le
    refine ⟨c+N*k,hvsmall.mono fun _ hx => hx.trans ?_⟩
    exact le_add_of_nonneg_right (by positivity)
  · have hsmallForce : δ*N < s*M := lt_of_not_ge hForce
    have hNlt : N < (s*M)/δ := (lt_div_iff₀ hδ).mpr (by nlinarith [hsmallForce])
    have hMN : N ≤ C*(s*2)*M := by
      have hm : (s*M)/δ ≤ (s*2*M)/δ :=
        div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hs.le hM]) hδ.le
      calc
        N ≤ (s*M)/δ := hNlt.le
        _ ≤ (s*2*M)/δ := hm
        _ = C*(s*2)*M := by dsimp only [C];ring
    refine ⟨c,?_⟩
    filter_upwards [hbound.filter_mono (ae_mono hsmall)] with x hx
    exact hx.trans (hMN.trans (le_add_of_nonneg_left (mul_nonneg hρ.le hN.le)))

end WeightedCalderon.CriticalRegularity
