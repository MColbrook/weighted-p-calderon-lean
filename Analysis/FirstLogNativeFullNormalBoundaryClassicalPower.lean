module

public import FirstLogNativeFullNormalBoundaryPowerRange
public import NativeC1WeakGradientAgreement
public import ContinuousOpenRange

/-! FIRST-log uniform true normal derivative power for an actual C1 scalar on the upper halfball. Actual native/classical derivative uniqueness and positive-volume continuity upgrade AE ranges. No new Holder/C1 construction is assumed in the later source composition; this helper retains its explicit true C1 representative premise. Attributed NativeFullNormalBoundaryClassicalPower. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_native_full_normal_boundary_classical_power_range {m : ℕ}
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
      ∀ vc : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
      ContDiffOn ℝ 1 vc (ball P R ∩ HalfSpace.upper (m+1)) →
      vc =ᵐ[domainMeasure (m+1) (ball P R ∩ HalfSpace.upper (m+1))]
        wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) (W+H)) →
      ∀ r : ℝ, 0 < r → r ≤ R → ∃ d : ℝ,
        ∀ x ∈ ball P r ∩ HalfSpace.upper (m+1),
          |PDE.partialDeriv (Fin.last m) vc x-d| ≤ C*(r/R)^(a : ℝ)*amp := by
  classical
  obtain ⟨a,C,Cscale,ha,ha1,hC,hCscale,hPower⟩ :=
    exists_first_log_uniform_native_full_normal_boundary_power_range hq2 hq E hE hEi K hK hKt
      J0 J1 hJ1 p θ N H0 hp hθ hθ1 hH0
  refine ⟨a,C,Cscale,ha,ha1,hC,hCscale,?_⟩
  intro b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS hsys hlog hzero hH
    P R hP hR hRK hχ hScale D Z Zref hband hcap vc hvc hvcAE r hr hrR
  let O := ball P R ∩ HalfSpace.upper (m+1)
  let Or := ball P r ∩ HalfSpace.upper (m+1)
  have hO : IsOpen O := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hOr : IsOpen Or := isOpen_ball.inter (HalfSpace.isOpen_upper (m+1))
  have hrO : Or ⊆ O := inter_subset_inter_left _ (ball_subset_ball hrR)
  have hGradient := native_C1_base_representative_gradient_ae_on_subdomain hO
    (show O ⊆ HalfSpace.upper (m+1) from inter_subset_right)
    (lowerOrderCLM (by omega : 1≤2) (W+H)) vc hvc hvcAE
  have hFirst : PDE.partialDeriv (Fin.last m) vc =ᵐ[domainMeasure (m+1) O]
      wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) := by
    rw [native_first_field_base_eq_lower_coordinate]
    filter_upwards [hGradient,
      (wkpGradientCLM_apply_ae (lowerOrderCLM (by omega : 1≤2) (W+H))).filter_mono
        (ae_mono (domainMeasure_le (show O ⊆ HalfSpace.upper (m+1) from inter_subset_right)))]
      with x hx hn
    exact (PDE.gradient_apply_eq_partialDeriv vc x (Fin.last m)).symm.trans
      ((congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z (Fin.last m)) hx).trans
        (hn (Fin.last m)))
  obtain ⟨d,hd⟩ := hPower b hb amp μ ε L hamp hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS
    hsys hlog hzero hH P R hP hR hRK hχ hScale hband hcap r hr hrR
  have hdUpper := (ae_restrict_iff' isOpen_ball.measurableSet).mp hd
  have hActual : ∀ᵐ x ∂domainMeasure (m+1) Or,
      x ∈ Or → ‖PDE.partialDeriv (Fin.last m) vc x-d‖ ≤ C*(r/R)^(a : ℝ)*amp := by
    filter_upwards [hFirst.filter_mono (ae_mono (domainMeasure_le hrO)),
      hdUpper.filter_mono (ae_mono (domainMeasure_le
        (show Or ⊆ HalfSpace.upper (m+1) from inter_subset_right)))]
      with x hx hn hxOr
    rw [hx]
    exact hn hxOr.1
  have hDiff : ContinuousOn (fderiv ℝ vc) O :=
    hvc.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hNormalCont : ContinuousOn (PDE.partialDeriv (Fin.last m) vc) Or :=
    (hDiff.clm_apply continuousOn_const).mono hrO
  refine ⟨d,?_⟩
  have hh := continuousOn_open_norm_bound_of_ae Or Or hOr Subset.rfl
    (PDE.partialDeriv (Fin.last m) vc) hNormalCont d (C*(r/R)^(a : ℝ)*amp) hActual
  simpa only [Real.norm_eq_abs] using hh

end WeightedCalderon.CriticalRegularity
