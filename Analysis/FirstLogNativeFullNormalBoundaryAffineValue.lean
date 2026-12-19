module

public import FirstLogNativeFullNormalBoundaryPowerRange
public import NativeHalfspaceAffineVerticalValue

/-! First-log uniform true affine vertical value range. Actual normal equation, bounded slope clipping and finite ACL integration retained. Uniform constants precede every log; true inverse-point b/Db budgets only. Attributed NativeFullNormalBoundaryAffineValue including its complete private scalar clipping proof; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

private theorem abs_sub_interval_clip_le (amp d v : ℝ) (hamp : 0 ≤ amp)
    (hlo : -amp ≤ v) (hhi : v ≤ amp) :
    |v-max (-amp) (min amp d)| ≤ |v-d| := by
  by_cases hl : d ≤ -amp
  · have he : max (-amp) (min amp d) = -amp := by
      rw [min_eq_right (by linarith : d ≤ amp),max_eq_left hl]
    rw [he,abs_of_nonneg (by linarith : 0 ≤ v- -amp),
      abs_of_nonneg (by linarith : 0 ≤ v-d)]
    linarith
  · by_cases hh : amp ≤ d
    · have he : max (-amp) (min amp d) = amp := by
        rw [min_eq_left hh,max_eq_right (by linarith : -amp ≤ amp)]
      rw [he,abs_of_nonpos (by linarith : v-amp ≤ 0),
        abs_of_nonpos (by linarith : v-d ≤ 0)]
      linarith
    · have he : max (-amp) (min amp d) = d := by
        rw [min_eq_right (by linarith : d ≤ amp),max_eq_right (by linarith : -amp ≤ d)]
      rw [he]

theorem exists_first_log_uniform_native_full_normal_boundary_affine_value_range {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p θ N H0 : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hH0 : 0 ≤ H0) :
    ∃ (a : ℝ≥0) (C Cscale Bv : ℝ), 0 < a ∧ a < 1 ∧ 0 < C ∧ 0 < Cscale ∧ 1 ≤ Bv ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ),ContDiff ℝ ∞ b →
      ∀ amp μ ε L : ℝ, 0 < amp → 0 < μ → μ ≤ N → 0 < ε → 1 ≤ L →
      ∀ (ϑ χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K ϑ W H J CJ Q S A B GQ GS →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), χ x = 1 → nativeFluxOwnLoad Q x = 0) →
      (∀ l j, ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        |nativeTangentDatumRow H (Fin.last m) l j x| ≤ H0) →
      lowerOrderCLM (by omega : 1≤2) W ∈ wkp0SubmoduleOn →
      ∀ (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f →
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ), P ∈ HalfSpace.boundary (m+1) →
      0 < R → ball P R ⊆ K → (∀ x ∈ ball P R, χ x = 1) → Cscale*R ≤ amp →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Z := nativeH1GradientField D (W+H)
      let Zref := nativeH1NormalReferenceField D W H (Fin.last m)
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        θ*μ ≤ ‖chartGradientMap E x (Z.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (Z.val (baseIndex (m+1) 1) x)‖ ≤ μ ∧
        θ*μ ≤ ‖chartGradientMap E x (Zref.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (Zref.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| ≤ amp) →
      ∀ r : ℝ, 0 < r → r ≤ R → ∃ d : ℝ, |d| ≤ amp ∧
        ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          dist (splitTangentialNormal x).1 (splitTangentialNormal P).1 < r/(4*Bv) ∧
            0 < x (Fin.last m) ∧ x (Fin.last m) ≤ r/(4*Bv) →
          |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) x-
            f (joinTangentialNormal ((splitTangentialNormal x).1,0))-d*x (Fin.last m)| ≤
              C*(r/R)^(a : ℝ)*amp*x (Fin.last m) := by
  classical
  obtain ⟨a,C,Cscale,ha,ha1,hC,hCscale,hPower⟩ :=
    exists_first_log_uniform_native_full_normal_boundary_power_range hq2 hq E hE hEi K hK hKt
      J0 J1 hJ1 p θ N H0 hp hθ hθ1 hH0
  obtain ⟨B,hB,hValue⟩ := exists_actual_native_halfspace_vertical_affine_value_bound (m := m)
  refine ⟨a,C,Cscale,B,ha,ha1,hC,hCscale,hB,?_⟩
  intro b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A Bmat GQ GS hsys hlog hzero hH
    hW f hf hfc hDatum P R hP hR hRK hχ hScale D Z Zref hband hcap r hr hrR
  obtain ⟨d,hd⟩ := hPower b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A Bmat GQ GS
    hsys hlog hzero hH P R hP hR hRK hχ hScale hband hcap r hr hrR
  let dc : ℝ := max (-amp) (min amp d)
  have hdc : |dc| ≤ amp := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let M : ℝ := C*(r/R)^(a : ℝ)*amp
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hdLocal := (ae_restrict_iff' isOpen_ball.measurableSet).mp hd
  have hnormal : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P r →
      |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x-dc| ≤ M := by
    filter_upwards [hdLocal,hcap] with x hx hc he
    have hv := abs_le.mp (hc (ball_subset_ball hrR he))
    exact (abs_sub_interval_clip_le amp d
      (wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x) hamp.le hv.1 hv.2).trans
        (by simpa only [Real.norm_eq_abs,M] using hx he)
  have hjoin : joinTangentialNormal ((splitTangentialNormal P).1,0) = P := by
    have hp : P (Fin.last m) = 0 := hP
    have he : ((splitTangentialNormal P).1,0) = splitTangentialNormal P := by
      apply Prod.ext
      · rfl
      · exact hp.symm
    rw [he]
    exact join_splitTangentialNormal P
  refine ⟨dc,hdc,?_⟩
  have hv := hValue W H hW f hf hfc hDatum (splitTangentialNormal P).1 r dc M hr hM
    (by simpa only [hjoin] using hnormal)
  exact hv

end WeightedCalderon.CriticalRegularity
