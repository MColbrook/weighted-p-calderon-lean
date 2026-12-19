module
public import InteriorVectorEquationTransport
public import NativeSuperlevelHeight

/-! Genuine interior Sobolev gain and superlinear superlevel decay for actual
bounded vector divergence loads. Uniform constants precede all subdomains of
one bounded container. Actual H10 cutoff graphs, real Sobolev embedding and the
true first-log-compatible Caccioppoli estimate construct the recurrence.
The bounded vector load enters quadratically; no load derivative is used.
Codex AI; attributed NativeBoundedSuperlevelSobolev/Decay and pinned PDEAtlas
zero-trace Sobolev proofs, Mathlib real Lp and measure-height inequalities. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def interiorVectorSuperlevelBudget (n : ℕ) (α Λ M H k K : ℝ) : ℝ :=
  (16*α*(n:ℝ)^2*Λ+6*α^2)*n*K^2*(H-k)^2+24*n*M^2

theorem exists_uniform_actual_vector_superlevel_sobolev_measure
    {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ,0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
        [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ A D : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j,‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      AESymmetricCoefficient D →
      ∀ (F : Fin n → DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V),
      (∀ v : H10SpaceOn n V,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ M : ℝ,0 ≤ M → (∀ j,∀ᵐ x ∂domainMeasure n V,‖F j x‖ ≤ M) →
      ∀ H k : ℝ,k ≤ H →
      (∀ᵐ x ∂domainMeasure n V,wkpBaseCoordinateCLM u x ≤ H) →
      (∀ i j,∀ᵐ x ∂domainMeasure n V,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=D i j x) →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
        (hη : tsupport η.toFun ⊆ V),
      (∀ x,0 ≤ η x ∧ η x ≤ 1) →
      ∀ K : ℝ,0 ≤ K → (∀ x,‖fderiv ℝ η.toFun x‖ ≤ K) →
      let T := lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)
      let v := cutoffH1ToH10 hV.isOpen η hη T
      MemLp (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V) ∧
      α^2*(eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q
        (domainMeasure n V)).toReal^2 ≤
          C^2*interiorVectorSuperlevelBudget n α Λ M H k K*
            (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains
    hWb (Nat.cast_pos.mpr (Fact.out : 0 < n)) hq2 hq
  refine ⟨C,hC,?_⟩
  intro V hV hVW A D hDnorm hDell hSym F u hEq M hM hF H k hk hupper hMatch η hη hη01 K hK hCutoff
  letI : IsFiniteMeasure (domainMeasure n V) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using
      (hWb.subset hVW).measure_lt_top (μ := volume)⟩
  let U := u-wkpConstant k
  let T := lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part U
  let v := cutoffH1ToH10 hV.isOpen η hη T
  have hEqU : ∀ w : H10SpaceOn n V,
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) U w =
        -(∑ j,⟪F j,derivCoordCLM j w⟫_ℝ) := by
    simpa only [one_smul] using actual_vector_divergence_affine_normalization A F u hEq 1 k
  have he := actual_interior_positive_vector_caccioppoli A D hDell hSym F U hEqU hMatch
    η hη hη01 Set.univ MeasurableSet.univ (measure_ne_top (domainMeasure n V) Set.univ)
    (subset_univ _) K hK hCutoff (fun _ => M) (fun _ => hM) hF
  change α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
    (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*K^2*
      (∫ x in Set.univ,‖wkpBaseCoordinateCLM T x‖^2 ∂domainMeasure n V)+
      24*(∑ _j : Fin n,M^2)*(domainMeasure n V).real
        (Set.univ ∩ {x | 0 < wkpBaseCoordinateCLM U x}) at he
  rw [setIntegral_univ,←real_L2_norm_sq_integral,Set.univ_inter] at he
  rw [native_shifted_superlevel_measure_identity u k] at he
  have hSum : (∑ i : Fin n,∑ j : Fin n,‖D i j‖) ≤ (n:ℝ)^2*Λ :=
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hDnorm i j))).trans_eq
      (by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul];ring)
  have hTail := (native_superlevel_tail_norm_of_upper_bound u H k hk hupper).2
  let e := (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x}
  have hFirst :
      (16*α*(∑ i : Fin n,∑ j : Fin n,‖D i j‖)+6*α^2)*n*K^2*
        ‖wkpBaseCoordinateCLM T‖^2 ≤
      (16*α*(n:ℝ)^2*Λ+6*α^2)*n*K^2*((H-k)^2*e) := by
    apply mul_le_mul
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg K)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      have hFactor := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 16*α)
      nlinarith only [hFactor]
    · exact hTail
    · exact sq_nonneg _
    · positivity
  have hEnergy : α^2*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖^2 ≤
      interiorVectorSuperlevelBudget n α Λ M H k K*e := by
    refine he.trans ?_
    refine (add_le_add hFirst le_rfl).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    dsimp only [interiorVectorSuperlevelBudget]
    ring
  obtain ⟨hMem,hS⟩ := hSob V hV.isOpen hVW v
  have hNorm : (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q
      (domainMeasure n V)).toReal ≤ C*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] using hh
  refine ⟨hMem,?_⟩
  have hSquare := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hNorm 2) (sq_nonneg α)
  have hEnergyScaled := mul_le_mul_of_nonneg_left hEnergy (sq_nonneg C)
  nlinarith only [hSquare,hEnergyScaled]

theorem exists_uniform_actual_vector_superlevel_measure_decay
    {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ,0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
        [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ A D : Fin n → Fin n → DerivLp n ∞ V,
      (∀ i j,‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α → AESymmetricCoefficient D →
      ∀ (F : Fin n → DerivLp n 2 V) (u : WkpSpaceOn n 1 2 V),
      (∀ v : H10SpaceOn n V,
        interiorVariableCoeffForm (multiplicationCoefficientOperator A) u v =
          -(∑ j,⟪F j,derivCoordCLM j v⟫_ℝ)) →
      ∀ M : ℝ,0 ≤ M → (∀ j,∀ᵐ x ∂domainMeasure n V,‖F j x‖ ≤ M) →
      ∀ H k h : ℝ,k < h → k ≤ H →
      (∀ᵐ x ∂domainMeasure n V,wkpBaseCoordinateCLM u x ≤ H) →
      (∀ i j,∀ᵐ x ∂domainMeasure n V,
        0 < wkpBaseCoordinateCLM (u-wkpConstant k) x → A i j x=D i j x) →
      ∀ (O : Set (EuclideanSpace ℝ (Fin n))),MeasurableSet O →
      ∀ (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
        (hη : tsupport η.toFun ⊆ V),
      (∀ x ∈ O,η.toFun x=1) → (∀ x,0 ≤ η x ∧ η x ≤ 1) →
      ∀ K : ℝ,0 ≤ K → (∀ x,‖fderiv ℝ η.toFun x‖ ≤ K) →
      (domainMeasure n V).real (O ∩ {x | h < wkpBaseCoordinateCLM u x}) ≤
        ((C^2*interiorVectorSuperlevelBudget n α Λ M H k K/α^2)/(h-k)^2)^(q.toReal/2)*
          ((domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x})^(q.toReal/2) := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_actual_vector_superlevel_sobolev_measure hWb hq2 hq hα hΛ
  refine ⟨C,hC,?_⟩
  intro V hV hVW A D hDnorm hDell hSym F u hEq M hM hF H k h hkh hk hupper hMatch O hO η hη hone hη01 K hK hCutoff
  obtain ⟨hMem,hs⟩ := hSob V hVW A D hDnorm hDell hSym F u hEq M hM hF H k hk hupper
    hMatch η hη hη01 K hK hCutoff
  have hHeight := native_superlevel_measure_height_bound hq2 hqtop u k h hkh O hO η hη hone hMem
  let a := (domainMeasure n V).real (O ∩ {x | h < wkpBaseCoordinateCLM u x})
  let e := (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x}
  let D0 := C^2*interiorVectorSuperlevelBudget n α Λ M H k K/α^2
  have hD0 : 0 ≤ D0 := by dsimp only [D0,interiorVectorSuperlevelBudget];positivity
  have hαsq : 0 < α^2 := sq_pos_of_pos hα
  have hMul := (mul_le_mul_of_nonneg_left hHeight (sq_nonneg α)).trans hs
  have hBound : (h-k)^2*a^(2/q.toReal) ≤ D0*e := by
    calc
      _ ≤ C^2*interiorVectorSuperlevelBudget n α Λ M H k K*e/α^2 :=
        (le_div_iff₀ hαsq).mpr (by
          calc
            (h-k)^2*a^(2/q.toReal)*α^2 = α^2*((h-k)^2*a^(2/q.toReal)) := mul_comm _ _
            _ ≤ _ := hMul)
      _ = D0*e := by dsimp only [D0];ring
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0:ENNReal)<2).trans_le hq2)
  exact superlinear_measure_bound_of_height_rpow measureReal_nonneg measureReal_nonneg hD0
    (sub_pos.mpr hkh) (ENNReal.toReal_pos hq0 hqtop) hBound

end WeightedCalderon.CriticalRegularity
