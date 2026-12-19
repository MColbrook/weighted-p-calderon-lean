module

public import FirstLogNativeFullNormalActiveBounds
public import HalfspacePowerRangeDecay

/-! Actual FIRST-log uniform normal boundary power. True source normal system, BOTH attained annuli, Piola-zero core and original sigma remain explicit; only true b/Db inverse-point budgets. No outside budget/Hessian. Attributed NativeFullNormalBoundaryPowerRange and actual halfspace all-H1 vector iteration; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_native_full_normal_boundary_power_range {m : ℕ}
    [Fact (0 < m+1)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p θ N H0 : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hH0 : 0 ≤ H0) :
    ∃ (a : ℝ≥0) (C Cscale : ℝ), 0 < a ∧ a < 1 ∧ 0 < C ∧ 0 < Cscale ∧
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
      ∀ r : ℝ, 0 < r → r ≤ R → ∃ d : ℝ,
        ∀ᵐ x ∂(domainMeasure (m+1) (HalfSpace.upper (m+1))).restrict (ball P r),
          ‖wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x-d‖ ≤
            C*(r/R)^(a : ℝ)*amp := by
  classical
  obtain ⟨α,Λ,Cg,hα,hΛ,hCg,hBounds⟩ :=
    exists_first_log_uniform_native_full_normal_active_bounds E hE hEi K hK hKt J0 J1 hJ1
      p θ N H0 hp hθ hθ1 hH0
  obtain ⟨a,Cp,ha,ha1,hCp,hPower⟩ :=
    exists_halfspace_all_H1_power_range_decay hq2 hq α Λ hα hΛ
  let Cscale : ℝ := Cg*(max N 0+1)
  have hCscale : 0 < Cscale := by dsimp only [Cscale]; positivity
  refine ⟨a,2*Cp,Cscale,ha,ha1,by positivity,hCscale,?_⟩
  intro b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS hsys hlog hzero hH
    P R hP hR hRK hχ hScale D Z Zref hband hcap r hr hrR
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  let M : ℝ := Cg*(μ+1)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMScale : M ≤ Cscale := by
    dsimp only [M,Cscale]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left N 0]) hCg.le
  have hMR : M*R ≤ 2*amp := by
    have hh := (mul_le_mul_of_nonneg_right hMScale hR.le).trans hScale
    linarith
  have hactual := hBounds b hb μ ε L hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS
    hsys hlog hzero (ball P R) hRK hχ hH hband
  have hEll := hactual.mono (fun x hx he => (hx he).1)
  have hA (i j) := hactual.mono (fun x hx he => (hx he).2.1 i j)
  have hF (i) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
      ‖nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i x‖ ≤ M*σ := by
    filter_upwards [hactual] with x hx he
    simpa only [M,mul_assoc,mul_comm,mul_left_comm] using (hx he).2.2 i
  obtain ⟨hJ,hJc,hLip,hJ0,hrows,hglobal,htrue,hLaw⟩ := hsys
  have hRange : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)), x ∈ ball P R →
      -amp ≤ wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x ∧
      wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x ≤ amp := by
    filter_upwards [hcap] with x hx he
    exact abs_le.mp (hx he)
  obtain ⟨d,hd⟩ := hPower P hP R hR
    (nativeNormalSkewCoefficient A B (Fin.last m))
    (nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m))
    (partialDerivCLM (Fin.last m) (W+H)) σ M (-amp) amp (2*amp)
    hσ hM (by linarith) (by positivity) (by linarith) hMR
    hRange hEll hA hF hLaw r hr hrR
  refine ⟨d,?_⟩
  filter_upwards [hd] with x hx
  exact hx.trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
