module
public import FirstLogCappedMaximumComponentSystem
public import InteriorVectorGeometricOscillation
public import CappedCollarCoefficient
public import CappedRelativeClippedSymmetry

/-! Source-only first-log uniform oscillation on a TRUE gradient collar.
The native coefficient equals its actual elliptic clipped field on the
displayed collar. Its actual differentiated equation has bounded VECTOR
divergence load, so the new range error is LINEAR R. All constants precede
all coefficient functions/domains/epsilon/caps/states. Only first log jets
on the true domain and genuine global gradient cap B are supplied.
No Holder or oscillation premise. Attributed reuse of CappedCollarCoefficient
and the checked actual vector De Giorgi chain; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000

theorem exists_first_log_uniform_capped_collar_oscillation
    {n : ℕ} [Fact (0 < n)] (p θ B J0 J1 : ℝ)
    (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 : ℝ} (hθk : θ ≤ k0) :
    ∃ ρ C M0 : ℝ,0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 ≤ M0 ∧
      ∀ {Ω V : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
      [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ B) →
      ∃ (W : WkpSpaceOn n 2 2 V)
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hV.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n V] wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B ∧
        (∀ᵐ x ∂domainMeasure n V,
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
          (0 < ‖Q‖ ∧ ∀ s : ℝ,|s| ≤ 1 → ∀ i : Fin n,
            ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → ball z R ⊆ V →
            (∀ᵐ x ∂volume.restrict (ball z R),
              k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤
                ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖) →
            ∀ j : ℕ,∃ d : ℝ,
              ∀ᵐ x ∂volume.restrict (ball z ((1/4 : ℝ)^j*R)),
                |wkpBaseCoordinateCLM
                  ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
                    partialDerivCLM i W) x-d| ≤ ρ^j*(1+C*R*M0))) := by
  obtain ⟨α,Λ,M,α0,hα,hΛ,hM,hα0,hSystem⟩ :=
    exists_first_log_capped_maximum_component_system (n := n)
      p θ B J0 J1 hp hθ hθ1 hB hJ1
  obtain ⟨ρ,C,hρ,hρ1,hC,hDecay⟩ :=
    exists_actual_vector_geometric_oscillation_decay (n := n) hq2 hq hα hΛ
  refine ⟨ρ,C,M*Real.sqrt (n : ℝ),hρ,hρ1,hC,
    mul_nonneg hM (Real.sqrt_nonneg _),?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase⟩ :=
    hSystem hΩ hΩb hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hweak hcap
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hCase with hzero |
    ⟨hμ,hMax,A,D,F,hA,hD,hDnorm,hDell,hFrep,hFbound,hRows,hSigned⟩
  · exact Or.inl hzero
  have hDsym := actual_native_relative_clipped_capped_matrix_symmetric
    p ‖Q‖ ε L (θ/Real.sqrt (n : ℝ)) α0 hε (zero_lt_one.trans_le hL)
    (fun x => Real.exp (b x))
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W)) D hD
  refine Or.inr ⟨hμ,?_⟩
  intro s hs i z R hR hz hCollar j
  obtain ⟨heq,hvalue,hload,_⟩ := hSigned s hs i
  let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
    partialDerivCLM i W
  let f (k : Fin n) := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F i k
  let v : WkpSpaceOn n 1 2 (ball z R) :=
    restrictCLM isOpen_ball.measurableSet hz u
  let a (k l : Fin n) := restrictDerivLp hz (A k l)
  let g (k : Fin n) := restrictDerivLp hz (f k)
  obtain ⟨haNorm,haEll⟩ :=
    capped_relative_coefficients_uniform_elliptic_on_component_collar hz W Q
      p ε L θ α0 k0 hθ.le hθk (fun x => Real.exp (b x))
      hQcap hCollar A D hA hD hDnorm hDell
  have heqAD := capped_relative_coefficients_eq_on_component_gradient_collar hz W Q
    p ε L θ α0 k0 hθ.le hθk (fun x => Real.exp (b x)) hQcap hCollar A D hA hD
  have haSym : AESymmetricCoefficient a := by
    intro k l
    have hkl := heqAD k l
    have hlk := heqAD l k
    have hc : a k l=a l k := by
      change restrictDerivLp hz (A k l)=restrictDerivLp hz (A l k)
      rw [hkl,hlk]
      apply Lp.ext
      filter_upwards [restrictDerivLp_apply_ae hz (D k l),
        restrictDerivLp_apply_ae hz (D l k),
        (hDsym k l).filter_mono (ae_mono (domainMeasure_le hz))] with x hx hy hh
      rw [hx,hy,hh]
    exact EventuallyEq.of_eq (congrArg
      (fun f : DerivLp n ∞ (ball z R) =>
        (f : EuclideanSpace ℝ (Fin n) → ℝ)) hc)
  have heqv := actual_vector_divergence_equation_restrict hV.isOpen isOpen_ball hz
    A f u heq
  have hgv (k : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z R),
      ‖g k x‖ ≤ M*Real.sqrt (n : ℝ) := by
    filter_upwards [restrictDerivLp_apply_ae hz (f k),
      (hload k).filter_mono (ae_mono (domainMeasure_le hz))] with x hx hb
    change ‖restrictDerivLp hz (f k) x‖ ≤ _
    rwa [hx]
  have hbase : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball z R)] wkpBaseCoordinateCLM u :=
    restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  have hvBound : ∀ᵐ x ∂volume.restrict (ball z R),
      |wkpBaseCoordinateCLM v x-0| ≤ 1 := by
    filter_upwards [hbase,hvalue.filter_mono (ae_mono (domainMeasure_le hz))] with x hx hb
    simpa only [hx,sub_zero] using hb
  obtain ⟨d,hd⟩ := hDecay (ball z R) isOpen_ball a haNorm haEll haSym g v heqv
    (M*Real.sqrt (n : ℝ)) (mul_nonneg hM (Real.sqrt_nonneg _)) hgv
    z R hR (Subset.refl _) 0 1 zero_lt_one hvBound j
  have hsmallR : ball z ((1/4 : ℝ)^j*R) ⊆ ball z R :=
    ball_subset_ball (mul_le_of_le_one_left hR.le
      (pow_le_one₀ (by norm_num) (by norm_num)))
  refine ⟨d,?_⟩
  filter_upwards [hd,hbase.filter_mono (ae_mono (domainMeasure_le hsmallR))]
    with x hx hrep
  rwa [hrep] at hx

end WeightedCalderon.CriticalRegularity
