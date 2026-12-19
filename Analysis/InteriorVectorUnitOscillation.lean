module
public import InteriorVectorUpperAlternative
public import InteriorVectorEquationTransport
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Normalization

/-! Actual normalized oscillation contraction with bounded VECTOR divergence
forcing. One side of the middle level occupies at least half the unit ball.
The actual upper theorem is applied to u or to the genuinely normalized
negative state with its negative vector load. No scalar derivative of the
load is introduced. Adapted with attribution from PDEAtlas Team's Apache-2.0
DeGiorgi/Oscillation.lean at the pinned commit; Codex AI composition. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem exists_actual_vector_unit_oscillation_contraction
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ δ ρ : ℝ,0 < δ ∧ δ ≤ 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ A : Fin n → Fin n → DerivLp n ∞
        (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
      (∀ i j,‖A i j‖ ≤ Λ) → AEUniformlyElliptic A α →
      AESymmetricCoefficient A →
      ∀ (F : Fin n → DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2))
        (u : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2)),
      (∀ v : H10SpaceOn n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      (∀ j,∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        ‖F j x‖ ≤ δ) →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        |wkpBaseCoordinateCLM u x| ≤ 1) →
      ∃ c : ℝ,|c| ≤ 1-ρ ∧
        ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1/2)),
          |wkpBaseCoordinateCLM u x-c| ≤ ρ := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : E) 2) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball
      (0 : E) (by norm_num))
  let μ := volume.restrict (ball (0 : E) 1)
  let ν := domainMeasure n (ball (0 : E) 2)
  letI : IsFiniteMeasure ν :=
    isFiniteMeasure_domainMeasure_of_isBounded isBounded_ball
  have hμν : μ ≤ ν := domainMeasure_le (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμν
  have hμpos : 0 < μ.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  obtain ⟨δ,τ,hδ,hδ1,hτ,hτ1,hdrop⟩ :=
    exists_actual_vector_upper_alternative (n := n) hq2 hq hα hΛ
      (div_pos hμpos (by norm_num : (0 : ℝ) < 2))
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1)
  let ρ := (1+τ)/2
  have hρ : 0 < ρ := by dsimp only [ρ];linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ];linarith
  refine ⟨δ,ρ,hδ,hδ1,hρ,hρ1,?_⟩
  intro A hA hEll hSym F u hu hf hnorm
  have hhalf : volume.restrict (ball (0 : E) (1/2)) ≤ ν :=
    domainMeasure_le (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 2))
  have hnormHalf := hnorm.filter_mono (ae_mono hhalf)
  have hMatch (i j : Fin n) : ∀ᵐ x ∂ν,
      0 < wkpBaseCoordinateCLM u x → A i j x=A i j x := by
    exact Eventually.of_forall (fun _ _ => rfl)
  by_cases hlow : μ.real univ/2 ≤ μ.real {x | wkpBaseCoordinateCLM u x ≤ 0}
  · have hd := hdrop A A hA hEll hSym F u hu hf
      (hnorm.mono fun _ hx => (abs_le.mp hx).2) hlow hMatch
    refine ⟨-(1-τ)/2,?_,?_⟩
    · rw [abs_div,abs_neg,abs_of_pos (sub_pos.mpr hτ1)]
      dsimp only [ρ]
      norm_num
      <;> linarith
    · filter_upwards [hd,hnormHalf] with x hx hb
      change |wkpBaseCoordinateCLM u x| ≤ 1 at hb
      apply abs_le.mpr
      dsimp only [ρ]
      exact ⟨by linarith [(abs_le.mp hb).1],by linarith⟩
  · have hcover : μ.real univ ≤
        μ.real {x | wkpBaseCoordinateCLM u x ≤ 0}+
        μ.real {x | 0 ≤ wkpBaseCoordinateCLM u x} :=
      (measureReal_mono fun x _ => le_total (wkpBaseCoordinateCLM u x) 0).trans
        (measureReal_union_le _ _)
    let v : WkpSpaceOn n 1 2 (ball (0 : E) 2) :=
      (-1 : ℝ) • (u-wkpConstant 0)
    let g (j : Fin n) := (-1 : ℝ) • F j
    have hv := actual_vector_divergence_affine_normalization A F u hu (-1) 0
    have hrep : (wkpBaseCoordinateCLM v : E → ℝ) =ᵐ[ν]
        fun x => -wkpBaseCoordinateCLM u x := by
      simpa only [sub_zero,neg_one_mul] using
        wkpBaseCoordinateCLM_smul_sub_constant_ae u (-1) 0
    have hg (j : Fin n) : ∀ᵐ x ∂ν,‖g j x‖ ≤ δ := by
      filter_upwards [Lp.coeFn_smul (-1 : ℝ) (F j),hf j] with x hx hb
      change g j x=(-1 : ℝ) • F j x at hx
      rw [hx,norm_smul]
      simpa only [norm_neg,norm_one,one_mul] using hb
    have hvupper : ∀ᵐ x ∂ν,wkpBaseCoordinateCLM v x ≤ 1 := by
      filter_upwards [hrep,hnorm] with x hx hb
      rw [hx]
      linarith [(abs_le.mp hb).1]
    have hvlow : μ.real univ/2 ≤ μ.real {x | wkpBaseCoordinateCLM v x ≤ 0} := by
      have heq : {x | wkpBaseCoordinateCLM v x ≤ 0} =ᵐ[μ]
          {x | 0 ≤ wkpBaseCoordinateCLM u x} := by
        filter_upwards [hrep.filter_mono (ae_mono hμν)] with x hx
        change (wkpBaseCoordinateCLM v x ≤ 0)=(0 ≤ wkpBaseCoordinateCLM u x)
        rw [hx]
        simp only [Set.mem_setOf_eq,neg_nonpos]
      rw [measureReal_congr heq]
      linarith [lt_of_not_ge hlow]
    have hvMatch (i j : Fin n) : ∀ᵐ x ∂ν,
        0 < wkpBaseCoordinateCLM v x → A i j x=A i j x :=
      Eventually.of_forall (fun _ _ => rfl)
    have hd := hdrop A A hA hEll hSym g v hv hg hvupper hvlow hvMatch
    refine ⟨(1-τ)/2,?_,?_⟩
    · rw [abs_div,abs_of_pos (sub_pos.mpr hτ1)]
      dsimp only [ρ]
      norm_num
      <;> linarith
    · filter_upwards [hd,hnormHalf,hrep.filter_mono (ae_mono hhalf)]
        with x hx hb heq
      change |wkpBaseCoordinateCLM u x| ≤ 1 at hb
      rw [heq] at hx
      apply abs_le.mpr
      dsimp only [ρ]
      exact ⟨by linarith,by linarith [(abs_le.mp hb).2]⟩

end WeightedCalderon.CriticalRegularity
