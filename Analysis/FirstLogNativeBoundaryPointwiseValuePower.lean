module

public import FirstLogNativeFullNormalBoundaryAffineValue
public import NativeOwnFaceBallGeometry
public import ContinuousBallRange

/-! First-log uniform actual pointwise affine-value power on the OWN interior ball. True normal slope, zero-trace ACL, own projection and continuous AE uniqueness are retained. Bounds only on b/Db at genuine inverse-chart points, no higher jets/outside budget. Attributed NativeBoundaryPointwiseValuePower. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_native_normal_boundary_pointwise_value_power {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p θ N H0 : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hH0 : 0 ≤ H0) :
    ∃ (Pflat : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
      (ν : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ) (κ0 : ℝ)
      (a : ℝ≥0) (Cscale Bv : ℝ),
      (∀ x, Pflat x = joinTangentialNormal ((splitTangentialNormal x).1,0)) ∧
      (∀ x, ν x = x (Fin.last m)) ∧ 0 < κ0 ∧ κ0 ≤ 1/4 ∧
      0 < a ∧ a < 1 ∧ 0 < Cscale ∧ 1 ≤ Bv ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ0 → ∃ Cv : ℝ, 0 < Cv ∧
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
      ∀ (y : EuclideanSpace ℝ (Fin (m+1))) (t : ℝ),
      y (Fin.last m) = t → 0 < t → Pflat y = P → 8*Bv*t ≤ R →
      ∀ vc : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContinuousOn vc (ball P R ∩ HalfSpace.upper (m+1)) →
      vc =ᵐ[domainMeasure (m+1) (ball P R ∩ HalfSpace.upper (m+1))]
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) →
      ∃ d : ℝ, |d| ≤ amp ∧ ∀ x ∈ ball y (κ*t),
        ‖vc x-f (Pflat x)-d*ν x‖ ≤ Cv*amp*(κ*t)*((κ*t)/R)^(a : ℝ) := by
  classical
  obtain ⟨a,Cn,Cscale,B,hA,hA1,hCn,hCscale,hB,hSource⟩ :=
    exists_first_log_uniform_native_full_normal_boundary_affine_value_range hq2 hq E hE hEi K hK hKt
      J0 J1 hJ1 p θ N H0 hp hθ hθ1 hH0
  obtain ⟨Pflat,ν,κ0,hFlat,hν,hκ0,hκ01,hGeom⟩ :=
    exists_actual_native_own_face_interior_ball_constant (m := m)
  refine ⟨Pflat,ν,κ0,a,Cscale,B,hFlat,hν,hκ0,hκ01,hA,hA1,hCscale,hB,?_⟩
  intro κ hκ hκκ0
  let Cv : ℝ := 2*Cn*(8*B)^(a : ℝ)/(κ*κ^(a : ℝ))
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hCv : 0 < Cv := by dsimp only [Cv]; positivity
  refine ⟨Cv,hCv,?_⟩
  intro b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A Bmat GQ GS hsys hlog hzero hH
    hW f hf hfc hDatum P R hP hR hRK hχ hScale D Z Zref hband hcap
    y t hy ht hPy hrR vc hvc hRep
  let r : ℝ := 8*B*t
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨d,hd,hValues⟩ :=
    hSource b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A Bmat GQ GS
      hsys hlog hzero hH hW f hf hfc hDatum P R hP hR hRK hχ hScale hband hcap r hr hrR
  have hRadius : r/(4*B) = 2*t := by dsimp only [r]; field_simp; ring
  have hSmall : ball y (κ*t) ⊆ ball P R ∩ HalfSpace.upper (m+1) := by
    intro x hx
    obtain ⟨hu,hTang,hLo,hHi,hBall⟩ := hGeom y t κ B hy ht hκ hκκ0 hB x hx
    refine ⟨?_,hu⟩
    rw [hPy] at hBall
    exact ball_subset_ball hrR hBall
  let M : ℝ := Cv*amp*(κ*t)*((κ*t)/R)^(a : ℝ)
  let F := fun x => vc x-f (Pflat x)-d*ν x
  have hCont : ContinuousOn F (ball y (κ*t)) :=
    (((hvc.mono hSmall).sub (hf.continuous.comp Pflat.continuous).continuousOn).sub
      (continuous_const.mul ν.continuous).continuousOn)
  have hIdentity : Cn*(r/R)^(a : ℝ)*amp*(2*t) = M := by
    have hRatio : r/R = (8*B)*(t/R) := by dsimp only [r]; ring
    have hSmallRatio : (κ*t)/R = κ*(t/R) := by ring
    dsimp only [M,Cv]
    rw [hRatio,hSmallRatio,Real.mul_rpow (by positivity : 0 ≤ 8*B) (by positivity : 0 ≤ t/R),
      Real.mul_rpow hκ.le (by positivity : 0 ≤ t/R)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hκ (a : ℝ))]
    <;> ring
  have hAE : ∀ᵐ x ∂volume.restrict (ball y (κ*t)), ‖F x-0‖ ≤ M := by
    filter_upwards [hValues.filter_mono
        (ae_mono (domainMeasure_le (hSmall.trans inter_subset_right))),
      hRep.filter_mono (ae_mono (domainMeasure_le hSmall)),
      ae_restrict_mem isOpen_ball.measurableSet] with x hv hxRep hx
    obtain ⟨hu,hTang,hLo,hHi,hBall⟩ := hGeom y t κ B hy ht hκ hκκ0 hB x hx
    have hPred :
        dist (splitTangentialNormal x).1 (splitTangentialNormal P).1 < r/(4*B) ∧
          0 < x (Fin.last m) ∧ x (Fin.last m) ≤ r/(4*B) := by
      have hPsplit : (splitTangentialNormal P).1 = (splitTangentialNormal y).1 := by
        rw [←hPy,hFlat y,split_joinTangentialNormal]
      rw [hPsplit,hRadius]
      exact ⟨by linarith,hu,by linarith⟩
    have hvx := hv hPred
    have hSame :
        ‖F x-0‖ =
          |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) x-
            f (joinTangentialNormal ((splitTangentialNormal x).1,0))-d*x (Fin.last m)| := by
      simp only [F,sub_zero,Real.norm_eq_abs,hFlat x,hν x,hxRep]
    rw [hSame]
    calc
      _ ≤ Cn*(r/R)^(a : ℝ)*amp*x (Fin.last m) := hvx
      _ ≤ Cn*(r/R)^(a : ℝ)*amp*(2*t) :=
        mul_le_mul_of_nonneg_left (by linarith : x (Fin.last m) ≤ 2*t) (by positivity)
      _ = M := hIdentity
  refine ⟨d,hd,?_⟩
  have hPoint := continuousOn_ball_norm_bound_of_ae F y (κ*t) hCont 0 M hAE
  intro x hx
  simpa only [F,sub_zero] using hPoint x hx

end WeightedCalderon.CriticalRegularity
